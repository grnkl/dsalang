import argparse
import os
import subprocess
import sys
import tempfile

# compile given source program using given executable
def run_transpiler(exe, src_file):
    try:
        with open(src_file, "r") as infile:
            child = subprocess.run(
                [exe], stdin=infile, # ./exe < src_file
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True
            )
    except OSError as e:
        print(f"Failed to execute {exe}: {e}")
        sys.exit(1)

    ## get first line of output ("OK" or error message)
    stderr = child.stderr.strip()
    info = stderr.splitlines()[0] if stderr else ""

    ## return exit code and info
    return child.returncode, info, child.stdout

# run generated module
def run_python_program(module_path):

    module_name = os.path.splitext(os.path.basename(module_path))[0]
    module_dir = os.path.dirname(os.path.abspath(module_path))
    ## main program simply imports the module,
    ## prints the result of calling main()
    ## and reports potential runtime errors
    main_code = f"""
import sys
sys.path.insert(0, r"{module_dir}")
import {module_name}

try:
    print({module_name}.main())
except Exception as e:
    print(e)
    sys.exit(1)
"""

    ## store main program as temporary file
    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False) as tmp:
        tmp.write(main_code)
        main_file = tmp.name

    ## run program
    try:
        child = subprocess.run(
            ["python3", main_file],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True
        )
    finally:
        os.remove(main_file)

    ## return exit code and output
    return child.returncode, child.stdout

# run individual test
def run_test(exe, filepath, mode, is_good):

    base, _ = os.path.splitext(filepath) # file name without extension
    exit_code, info, output_code = run_transpiler(exe, filepath) # compile source program

    if is_good: # good test
        
        ## if transpiler reports compilation error
        if info != "OK" or exit_code != 0:
            return False, (info,"OK")

        ## successful compilation suffices for parsing and typechecking tests
        if mode != "codegen":
            return True, ("OK","OK")

        ## generated Python module
        module_path = base + ".py"
        with open(module_path, "w") as f:
            f.write(output_code)

        ## ensure module was indeed generated
        if not os.path.isfile(module_path):
            print(f"Python module not generated: {module_path}")
            sys.exit(1)

        ## output file contains the test's expected output
        output_file = base + ".output"

        ## ensure output file exists
        if not os.path.isfile(output_file):
            print(f"Missing output file: {output_file}")
            sys.exit(1)

        ## read expected output
        with open(output_file) as f:
            exp_out = f.read()

        exit_code, output = run_python_program(module_path) # run generated module

        os.remove(module_path) # delete generated module

        out = output.strip()
        exp = exp_out.strip()

        ## program must exit successfully and with the expected output
        success = (exit_code == 0 and out == exp)
        return success, (out,exp)
    
    else: # bad test
        
        ## expected error message depends on mode        
        err_msgs = { "parse": "SYNTAX", "typecheck": "TYPE" }
        
        ## failed compilation with appropriate error message
        ## suffices for parse and typecheck tests
        if mode != "codegen":
            exp_err = f"{err_msgs[mode]} ERROR"
            return (info == exp_err and exit_code != 0), (info, exp_err)
        
        ## if transpiler reports compilation error
        if info != "OK" or exit_code != 0:
            return False, (info,"OK")
        
        ## path of generated Python module
        module_path = base + ".py"
        with open(module_path, "w") as f:
            f.write(output_code)

        ## ensure module was indeed generated
        if not os.path.isfile(module_path):
            print(f"Python module not generated: {module_path}")
            sys.exit(1)

        exit_code, output = run_python_program(module_path) # run generated module

        os.remove(module_path) # delete generated module

        ## get first line of output
        output = output.strip()
        info = output.splitlines()[0] if output else ""

        ## program must fail reporting runtime error
        return (info == "RUNTIME ERROR" and exit_code != 0), (info,"RUNTIME ERROR")


# collect and return all .dsa files in given directory
def collect_tests(dir):
    tests = []

    ## ensure directory exists
    if not os.path.isdir(dir):
        print(f"Missing directory: {dir}")
        sys.exit(1)

    for f in os.listdir(dir): # for each file in the directory
        if f.endswith(".dsa"): # keep only the ones ending with .dsa
            tests.append(os.path.join(dir, f))

    return sorted(tests)

# run collection of tests (good tests or bad mode-specific tests)
def run_collection(exe, tests, mode, header, failed, is_good):
    print(f"\n=== {header} ===\n")

    ## total number of tests and number of tests passed
    total = len(tests)
    passed = 0

    for i, filepath in enumerate(tests, 1): # start test count from 1
        name = os.path.basename(filepath)
        print(f"[{i:3d}/{total:3d}] {name:36s} ... ", end="")
        sys.stdout.flush()

        ok, info = run_test(exe, filepath, mode, is_good) # run individual test

        if ok:
            passed += 1
            print("OK")
        else:
            print("FAILED")
            failed.append((filepath, info)) # store failed tests info for printing

    print(f"\nPassed {passed}/{total}")


def main():
    # parse arguments
    parser = argparse.ArgumentParser()
    parser.add_argument("--parse", action="store_true") # store_true -> args.parse == True
    parser.add_argument("--typecheck", action="store_true")
    parser.add_argument("--codegen", action="store_true")

    args = parser.parse_args()

    if not (args.parse or args.typecheck or args.codegen):
        print("No test mode specified")
        sys.exit(1)

    modes = []
    if args.parse:
        modes.append("parse")
    if args.typecheck:
        modes.append("typecheck")
    if args.codegen:
        modes.append("codegen")

    # check if transpiler executable exists
    exe = os.path.abspath("dsalang")

    if not os.path.isfile(exe):
        print("Missing 'dsalang' executable")
        sys.exit(1)

    # run tests, collect results

    ## list of failed tests (filepath + the unexpected output)
    failed = []

    ## run good tests first (independent of specified modes)
    mode = "codegen" if args.codegen else "typecheck" if args.typecheck else "parse"
    tests = collect_tests(os.path.join("testsuite", "good"))
    header = "GOOD TESTS"
    run_collection(exe, tests, mode, header, failed, is_good=True)

    ## run bad test for each specified mode
    for mode in modes:
        tests = collect_tests(os.path.join("testsuite", mode))
        header = f"BAD {mode.upper()} TESTS"
        run_collection(exe, tests, mode, header, failed, is_good=False)

    ## report failed tests
    if failed:
        print("\nFailures:")
        for path, (output, expected) in failed:
            print(f"--- {path} ---")
            print(f"Expected:")
            print("\n".join("    " + line for line in str(expected).splitlines()))
            print(f"Got:")
            print("\n".join("    " + line for line in str(output).splitlines()))
            print()
        sys.exit(1)

    print("\nAll tests passed!")
    sys.exit(0)


if __name__ == "__main__":
    main()
