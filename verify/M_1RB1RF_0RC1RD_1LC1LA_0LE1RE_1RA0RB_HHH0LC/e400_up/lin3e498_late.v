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
From L3 Require Import lin3e223_place.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_fin lin3e498_cross lin3e38_win lin3e498_words lin3e69_stop lin3e481_width lin3e498_value lin3e498_land lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem late_high n :
 highWindow (n+45) (n+50) (n+50) (new_c n).
Proof.
 split;[apply late_land|].
 pose proof (P2_ka (n+45) ltac:(lia)) as HP. fold (upperP (n+45)) in HP.
 pose proof (size_high n) as V.
 pose proof (radix_Z n) as R. pose proof (lin3e19_can.p4_pos n) as F.
 destruct (powers_high n) as (_ & B & G & J).
 pose proof (lin3e498_words.wNF_Tv n) as T.
 pose proof (lin3e498_words.wx_Tv n) as X.
 pose proof (lin3e498_words.w4_Tv n) as Y.
 set (x:=Tv (wxL2 n)) in *. set (M:=(4^N.of_nat (S (S (n+50))))%N).
 pose proof (radix_Z (S (S (n+50)))) as ZM. fold M in ZM.
 pose proof (radix_Z (n+50)) as ZH.
 assert (Q:(0<x<M)%N) by lia.
 assert (A:Z.to_N ((D02K (n+45)+4*new_c n) mod 4^Z.of_nat (S (S (n+50))))=(M-x)%N).
 { rewrite <-p4_eq,high_value. cbv zeta. unfold D02K. fold (upperP (n+45)).
   rewrite Z.mod_small;lia. }
 rewrite A.
 assert (D:((M-x) mod 4=0)%N).
 { pose proof (Tv_mod4 (wxL2 n)) as H. fold x in H.
   pose proof (N.div_mod x 4 ltac:(lia)) as E. lia. }
 apply (mwinF_word _ _ _ _ (wxL2 n) (w4L2 n));try lia.
 - fold M. replace (M-(M-x))%N with x by lia. apply N.mod_small. lia.
 - apply lin3e498_words.wx_NF.
 - rewrite lin3e498_words.wx_len. lia.
 - apply lin3e498_words.wx_ok.
 - apply lin3e498_words.w4_NF.
 - rewrite lin3e498_words.w4_len. lia.
 - apply lin3e498_words.w4_ok.
Qed.
