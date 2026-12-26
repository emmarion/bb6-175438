From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e224_class lin3e224_margin lin3e228_loop lin3e259_block lin3e83_law lin3e221_loop lin3e221_next lin3e35_hcr lin3e137_cnt.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma count_gap n irr :
 let ka:=level n in let N:=cntA (S n) irr in
 4*N+2*ka+3<=P0K ka<=4*N+2*ka+9.
Proof.
 intros ka N.
 pose proof (lK_Z ka ltac:(unfold ka,level;lia)) as D.
 replace ka with (S (S n+2)) in D at 1 by (unfold ka,level;lia).
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in D by lia.
 pose proof (kL_closed (S n)) as E.
 assert (F:(Z.of_nat (P0K ka)=23*Z.of_N (lK ka)+4)%Z).
 { unfold P0K. lia. }
 assert (J:ka=S n+3) by (unfold ka,level;lia).
 unfold N,cntA. destruct (Nat.even (S n));destruct irr;lia.
Qed.
Local Opaque P0K cntA level.
Theorem window_chunks n irr A Q j p :
 window (level n) (indexAt A Q) (waitingAt A Q) j ->
 p<=j -> 2*pairsAt A (Q+p)<=cntA (S n) irr.
Proof.
 intros [_ [_ W]] L. pose proof (count_gap n irr) as B. cbv zeta in B.
 unfold margin,smallIndex,pK,indexAt,pairsAt in *. lia.
Qed.
Lemma forward_window A Q i look ka :
 2<=A -> window ka (indexAt A Q) (waitingAt A Q) (i+look) -> 3<=look ->
 window ka (indexAt A (Q+i+1)) (waitingAt A (Q+i+1)) (look-1).
Proof.
 unfold window,indexAt,pairsAt,waitingAt,margin,smallIndex,largeExp. lia.
Qed.
