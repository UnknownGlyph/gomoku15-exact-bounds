#!/bin/bash
# usage: diffrun.sh N seed emin emax hmax cap engine_args...
IVSOLVE=${IVSOLVE:-./ivsolve}; V298=${V298:-./v298}
N=$1; S=$2; EMIN=$3; EMAX=$4; HMAX=$5; CAP=$6; shift 6
"$IVSOLVE" gen $N $S $EMIN $EMAX $HMAX $CAP > gen_$S.txt
awk '{print $2, 50000000, $3, $4, $5}' gen_$S.txt | "$V298" --batch-superset --clear-tt-each "$@" > v298_$S.txt
paste -d' ' <(cut -d' ' -f1-3 gen_$S.txt) <(grep -o 'answer=[A-Z]*' v298_$S.txt) | awk '{t=$1; a=$4; n++; if(a=="answer=FALSE"&&t==1)bad++; if(a=="answer=TRUE"&&t==0)badT++; if(a=="answer=TIMEOUT")to++; if(t==1)tw++} END{print "seed", "'$S'", "n",n,"black_wins",tw,"unsound_FALSE",bad+0,"wrong_TRUE",badT+0,"timeout",to+0}'
