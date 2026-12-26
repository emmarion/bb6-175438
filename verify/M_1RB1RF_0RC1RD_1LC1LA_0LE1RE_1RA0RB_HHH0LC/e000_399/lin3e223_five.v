From L3 Require lin3e137_cnt lin3e210_six lin3e221_blocks lin3e221_full lin3e221_next lin3e221_start lin3e222_five lin3e223_cycle lin3e35_kap lin3e35_wok lin3e36_res lin3e36_resK lin3e83_law lin3e92_inv.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e36_resK lin3e210_six lin3e83_law lin3e92_inv lin3e35_wok lin3e137_cnt lin3e221_blocks lin3e221_full lin3e221_start lin3e221_next lin3e222_five lin3e223_cycle.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fit24 : fitsK 5 21.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma room24 : 24<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma gates_five i t : i<=80 -> t<=20 -> 8*t+26<=4*i -> gates 5 i t.
Proof.
 intros I T D.
 assert (M:forall a b, a<=86 -> b<=22 -> 8*b+26<=4*a -> mergeOK 5 a b).
 { intros a b E L H. apply regular_index;[lia| |].
   - unfold valOKh. change (2*Z.of_nat (hK 5)+2)%Z with 20%Z. lia.
   - unfold smallIndex,pK. pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia. }
 split;[apply M;lia|]. split;[apply M;lia|].
 split;[exact (proj1 (M (i+4) (S t) ltac:(lia) ltac:(lia) ltac:(lia)))|apply M;lia].
Qed.
Lemma tokens16 : token_floor 5 15 2.
Proof.
 exact (less_floor 5 15 2 (floor_out 5 13 9 2 ltac:(lia) fit16 (le_n 13) (proj1 merge15))).
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e221_place.gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap lin3e220_choice.signedM lin3e222_child.afterChild P0K lin3e213_pair.sizeM PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth cntA lin3e78_old.chk.
Local Opaque lin3e222_pair.produced w14 behind.
