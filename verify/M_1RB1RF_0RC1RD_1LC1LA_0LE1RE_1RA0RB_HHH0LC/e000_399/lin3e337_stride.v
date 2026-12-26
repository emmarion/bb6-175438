From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e323_stride lin3e255_depth lin3e337_keep lin3e337_turn lin3e318_depth.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition KeepSpan p :=
 forall n N l v A (b:nat->nat) (D:nat->list run->Prop) Q c t,
 2<=A -> 0<t<=p ->
 (forall q, Q<=q<Q+t -> ready_at n N v A b q /\ Propagate (level n) v A q b D) ->
 Keep n N l v A Q b D c ->
 exists dst, c -[tm]->+ dst /\ Keep n N l v A (Q+t) b D dst.
Local Opaque Keep ready_at.
Lemma keep_one : KeepSpan 1.
Proof.
 intros n N l v A b D Q c t B T G R. assert (t=1) by lia. subst t.
 destruct (G Q ltac:(lia)) as [[P [U F]] A1].
 exact (keep_turn n N l v A Q b D c B P U F A1 R).
Qed.
Lemma keep_double p : 0<p -> KeepSpan p -> KeepSpan (p+p).
Proof.
 intros P Law n N l v A b D Q c t B T G R.
 destruct (le_dec t p) as [L|L].
 - exact (Law n N l v A b D Q c t B ltac:(lia) G R).
 - destruct (Law n N l v A b D Q c p B ltac:(lia) (fun q H=>G q ltac:(lia)) R)
    as (mid & M & F).
   destruct (Law n N l v A b D (Q+p) mid (t-p) B ltac:(lia) (fun q H=>G q ltac:(lia)) F)
    as (dst & J & E).
   replace (Q+p+(t-p)) with (Q+t) in E by lia.
   exists dst. exact (conj (progress_trans _ _ _ _ M J) E).
Qed.
Definition Tracking d := lin3e318_depth.DepthInv d /\ KeepSpan (turns d).
Theorem depth_successor d : 3<=d -> Tracking d -> Tracking (S d).
Proof.
 intros K [H R]. split;[exact (lin3e318_depth.depth_successor d K H)|].
 rewrite double_turns by exact K. apply keep_double;[unfold turns;pose proof (Nat.pow_nonzero 2 (d-3) ltac:(lia));lia|exact R].
Qed.
Theorem all_depths d : 3<=d -> Tracking d.
Proof.
 intro K. induction K.
 - exact (conj (lin3e318_depth.all_depths 3 (le_n 3)) keep_one).
 - exact (depth_successor _ K IHK).
Qed.
