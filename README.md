# Programming Language for Implementing Data Structures and Algorithms

Front end implementation for a programming language designed for implementing data structures and algorithms.

## Setup

```bash
git clone https://github.com/grnkl/dsalang.git
cd dsalang
make
```

The `dsalang` executable can then be found in the main directory.

## Usage

```bash
./dsalang < file.dsa
```

If the input program is syntactically correct and well-typed, the output is `OK`. Otherwise, an error message is printed.

## Testing

```bash
python3 testing.py [--parse] [--typecheck] [--codegen]
```

At least one of the options `--parse`, `--typecheck`, or `--codegen` is required.

Note: this script was written under the assumption that Python is the target language (although the language itself is not tied to Python; alternative back ends are possible). A code generator is not yet implemented, so running with the `--codegen` option results in the positive tests failing.
