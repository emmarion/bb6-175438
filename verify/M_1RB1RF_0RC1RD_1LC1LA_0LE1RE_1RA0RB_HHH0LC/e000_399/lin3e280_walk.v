From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3c9_glue lin3e20_asc lin3e20_zone lin3e223_place lin3e247_paid lin3e249_fall lin3e249_room lin3e250_walk lin3e257_budget lin3e258_forecast lin3e279_rows lin3e280_gap lin3e41_tow lin3e9_inv lin3e9_ret lin3m2_ahalf lin3r_round.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e247_paid lin3e249_room lin3e249_fall lin3e258_forecast lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3m2_ahalf.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e20_asc lin3e9_inv lin3e279_rows lin3e250_walk lin3e20_zone lin3e9_ret lin3c9_glue lin3e223_place lin3e280_gap.
Local Open Scope nat_scope.
Definition residue ds p v R :=
 WOv (final5 (v+size5 (child_size ds) p)) *> 0inf=den R 0inf.
Definition walk_back ds ss r s m l p v dst :=
 exists a R Bs,
 let B:=rebuild ds ss r a R in
 residue ds p v R /\ (2<=a)%N /\ ge2 Bs /\ dst=Walk l Bs a R /\
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s m-2)) *> den B 0inf.
Local Opaque lin3e230_cost.thirdGap forecast coin restored bigToken.
Theorem unwind ds ss r s n l p b v dst :
 sent_rows ds ss r s n l p b v dst ->
 walk_back ds ss r s n l p v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & m & X & Y & M & T).
 destruct t as [|e t].
 - destruct T as (-> & _ & _ & W & Z & w & X0 & _ & _ & _ & _ & a & A & _ & Eq).
   destruct (suffix5 (final5 (v+size5 (S (Pnx (dP d))) p))) as (R & L).
   exists a,R,Bs. split;[exact L|]. split;[exact A|]. split;[exact Y|]. split.
   + rewrite Eq. unfold overflow5,Walk. rewrite L. reflexivity.
   + exact (restore_row _ _ _ _ _ _ a R X).
 - destruct z as [|z zs];[contradiction|].
   set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)) in *.
   destruct (IH (z::zs) r' u m (ls l (btoks Bs)) T)
     as (a & R & Us & L & A & Ge & Eq & Gap).
   exists a,R,(Us++Bs). split;[exact L|]. split;[exact A|]. split.
   + apply Forall_app. exact (conj Ge Y).
   + split.
     * rewrite Eq. unfold Walk. rewrite btoks_app,ls_app. reflexivity.
     * rewrite lin3e9_ret.gapsR_app,Gap.
       rewrite (child_coin d r rs G g gf u m M).
       exact (restore_row _ _ _ _ _ _ (coin d r row)
         (rebuild (e::t) (z::zs) r' a R) X).
Qed.
