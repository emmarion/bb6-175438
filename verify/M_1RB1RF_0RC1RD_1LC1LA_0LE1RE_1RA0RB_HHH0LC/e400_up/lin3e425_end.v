From L3 Require lin3e277_rows.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e257_peak lin3e257_jump lin3e258_scale lin3e289_part lin3e391_top lin3e230_cost lin3e391_range lin3e391_margin lin3e391_narrow lin3e288_class lin3e421_seed lin3e424_lifts lin3e425_enter lin3e425_guard lin3e425_stop lin3e393_column.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma read_allowed d x top h :
 (sizeTest d (x,top)<=dM d) ->
 accepts d x top -> narrow d x top ->
 gap_band (dP d) h (gap_at (dP d) top) -> allowed d x top.
Proof.
 destruct top as [[[i G] [g|]] [f|]];intros X A N H;try contradiction.
 change (gap_band (dP d) h (thirdGap (dP d) f)) in H.
 pose proof (four_pos h). unfold gap_band in H.
 split;[exact X|]. split;[exact (proj1 N)|]. split;[lia|exact A].
Qed.
Local Opaque sizeTest jumpR accepts narrow gap_at allowed.
Theorem born_end d r u x out h :
 LvD d -> fixedClass d -> regular d -> ad_gates d ->
 top_budget d r (born_fields d u) 3 -> (x,out)=jumpR d r (born_fields d u) 2 ->
 gap_band (dP d) h (gap_at (dP d) out) -> narrow d x out ->
 lin3e277_rows.last_test d x out ->
 (sizeTest d (x,out)<=dM d) /\ allowed d x out /\ end_run d x out.
Proof.
 intros D K V G T Eq B N Test.
 pose proof (born_accepts d r u D K V G T) as A.
 cbv zeta in A. rewrite <-Eq in A. cbn [fst snd] in A.
 destruct T as (Non & M & _).
 pose proof (earlier _ _ _ _ D Non M 2%nat ltac:(lia)) as H.
 rewrite jump_exact in Eq by exact (proj1 (proj2 D)). rewrite <-Eq in H.
 pose proof (read_allowed d x out h H A N B) as F.
 exact (conj H (conj F (ad_end d x out Test F))).
Qed.
