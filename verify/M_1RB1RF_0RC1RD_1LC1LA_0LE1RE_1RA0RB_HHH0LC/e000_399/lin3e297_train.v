From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_train lin3e214_end lin3e216_room lin3e38_lvk lin3e233_middle lin3e292_room lin3e292_end lin3e292_choose lin3e292_sweep lin3e292_return.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e116_abs lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train_ceiling o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 trv (widthAt o p) (creditAt o q p I)<=48*p4 (p+q).
Proof.
 intros A B. pose proof (four_pos q) as F. pose proof (four_pos p) as T.
 assert (H:creditAt o q p I+2<=12*p4 q).
 { destruct B. unfold creditAt. destruct o;lia. }
 pose proof (trv_formula (widthAt o p) (creditAt o q p I)) as E.
 pose proof (four_pos (widthAt o p)) as W.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ W) H) as U.
 rewrite p4plus. unfold widthAt in *. destruct o;try rewrite fourS in *;nia.
Qed.
Local Opaque p4.
Theorem back_ceiling o q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 backValue o q p I B<=8192*p4 (p+q).
Proof.
 intros A M H. pose proof (train_ceiling o _ _ _ A M) as T.
 pose proof (compare_p4 q (p+q) ltac:(lia)) as C.
 pose proof (compare_p4 p (p+q) ltac:(lia)) as D.
 pose proof (p4_Lp p) as E. pose proof (p4_Lp (S p)) as F. rewrite fourS in E. rewrite !fourS in F.
 destruct A as [L G]. pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as X. rewrite <-p4_eq in X.
 unfold backValue,score,sizeAt,totalLen,exitValue,heightAt,extent,widthAt in *.
 destruct o;cbv iota;rewrite !Nat2Z.inj_add;try lia.
 replace (S (2+(p+S q))) with (S (S (S (S (p+q))))) by lia.
 rewrite !fourS. lia.
Qed.
