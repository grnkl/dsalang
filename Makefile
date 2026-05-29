SRC_DIR=src
GEN_DIR=.generated
GRAMMAR=$(SRC_DIR)/DSALang.cf

# source files
SRC_FILES=$(SRC_DIR)/DSALang.hs \
          $(SRC_DIR)/Annotated.hs \
          $(SRC_DIR)/TypeChecker.hs \
          $(SRC_DIR)/CodeGen.hs \
          $(SRC_DIR)/Contexts.hs \
          $(SRC_DIR)/Utils.hs \
          $(SRC_DIR)/Print.hs \
          $(GRAMMAR) dsalang.cabal stack.yaml

# files automatically generated from BNFC
GEN_FILES= \
  $(GEN_DIR)/DSALang/Abs.hs \
  $(GEN_DIR)/DSALang/Lex.x \
  $(GEN_DIR)/DSALang/Par.y

.PHONY: dsalang
dsalang: $(SRC_FILES) $(GEN_FILES) $(GRAMMAR)
# 	stack exec bnfc -- --haskell -d -o $(GEN_DIR) $(GRAMMAR)
	stack install --local-bin-path=.

$(GEN_FILES): $(GRAMMAR)
	stack exec bnfc -- --haskell -d -o $(GEN_DIR) $(GRAMMAR)

.PHONY: clean
clean:
	rm -rf dsalang $(GEN_DIR)/DSALang/*
	stack clean
