From L3 Require lin3e19_can.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3s7_blk.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e37_winc lin3e38_sz lin3e223_place.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e12_inv2 lin3e12_unit2 lin3e498_num lin3e38_win lin3e498_words lin3e481_width lin3e498_value lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem late_land n :
 Wok2 (upperP (n+45)) (n+50) (new_c n)=true.
Proof.
 pose proof (P2_ka (n+45) ltac:(lia)) as HP. fold (upperP (n+45)) in HP.
 pose proof (size_high n) as V.
 pose proof (radix_Z n) as R. pose proof (lin3e19_can.p4_pos n) as F.
 destruct (lin3e498_words.wIn_ok n) as (l1 & s1 & E1 & Hs1).
 destruct (lin3e498_words.wOut_ok n) as (l2 & s2 & E2 & Hs2).
 pose proof (pow4_Lp (n+49)) as L. rewrite (pw n 49) in L.
 change (4^N.of_nat 49)%N with 316912650057057350374175801344%N in L.
 apply (Wok2_word _ _ _ (uL2 n) l1 s1 l2 s2); try lia.
 - exact (high_last n).
 - rewrite high_mod,high_last by (try lia;apply regP2;lia).
   rewrite high_value. cbv zeta.
   set (T:=Tv (wNF (uL2 n))).
   replace (-12-3*Z.of_N (N.of_nat (upperP (n+45)))+4-
    (p4 (S (n+50))-5-3*Z.of_nat (upperP (n+45))-Z.of_N T-3))
    with (Z.of_N T+(-1)*mZ (n+50)) by (unfold mZ;rewrite <-p4_eq;lia).
   rewrite Z.mod_add by (pose proof (mZ_pos (n+50));lia).
   rewrite Z.mod_small;[apply N2Z.id|].
   pose proof (lin3e498_words.wNF_Tv n) as A. fold T in A.
   unfold mZ. rewrite <-p4_eq,(proj1 (proj2 (powers_high n))). lia.
 - apply lin3e498_words.wNF_NFu.
 - apply lin3e498_words.wNF_len.
 - exact E1.
 - exact E2.
Qed.
