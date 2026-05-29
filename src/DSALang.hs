import System.Exit        (exitFailure)
import System.IO          (hPutStrLn, stderr)

import DSALang.Par      (pProg, myLexer)
import TypeChecker        (typecheck)
-- import CodeGen            (generateCode)

compile :: String -> IO ()
compile s = do
  let ts = myLexer s
  case pProg ts of
    Left err  -> do
      hPutStrLn stderr "SYNTAX ERROR"
      hPutStrLn stderr err
      exitFailure
    Right tree -> do
      case typecheck tree of
        Left err -> do
          hPutStrLn stderr "TYPE ERROR"
          hPutStrLn stderr err
          exitFailure
        Right tree' -> do
          hPutStrLn stderr "OK"
          -- mapM_ putStrLn $ generateCode tree'

main :: IO ()
main = getContents >>= compile
