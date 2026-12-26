From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e255_depth lin3e445_stride lin3e462_span lin3e463_keep lin3e463_turn.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition StoreSpan p :=
 forall n irr l v A (b:nat->nat) T0 Q c t,
 2<=A -> 0<t<=p ->
 (forall q, Q<=q<Q+t -> ready_root n irr v A b q /\ PropBoth (level n) irr v A q b T0) ->
 Store n irr l v A Q b T0 c ->
 exists dst, c -[tm]->+ dst /\ Store n irr l v A (Q+t) b T0 dst.
Local Opaque Store ready_root.
Lemma start_span : StoreSpan 1.
Proof.
 intros n irr l v A b T0 Q c t B T G R. assert (t=1) by lia. subst t.
 destruct (G Q ltac:(lia)) as [[P [U F]] Keep].
 exact (advance_store n irr l v A Q b T0 c B P U F Keep R).
Qed.
Lemma double_span p : 0<p -> StoreSpan p -> StoreSpan (p+p).
Proof.
 intros P Law n irr l v A b T0 Q c t B T G R.
 destruct (le_dec t p) as [L|L].
 - exact (Law n irr l v A b T0 Q c t B ltac:(lia) G R).
 - destruct (Law n irr l v A b T0 Q c p B ltac:(lia) (fun q H=>G q ltac:(lia)) R)
    as (mid & M & F).
   destruct (Law n irr l v A b T0 (Q+p) mid (t-p) B ltac:(lia) (fun q H=>G q ltac:(lia)) F)
    as (dst & J & E).
   replace (Q+p+(t-p)) with (Q+t) in E by lia.
   exists dst. exact (conj (progress_trans _ _ _ _ M J) E).
Qed.
Definition DepthInv d := lin3e445_stride.DepthInv d /\ StoreSpan (turns d).
Theorem depth_successor d : 3<=d -> DepthInv d -> DepthInv (S d).
Proof.
 intros K [H R]. split;[exact (lin3e445_stride.depth_successor d K H)|].
 rewrite double_turns by exact K. apply double_span;[unfold turns;pose proof (Nat.pow_nonzero 2 (d-3) ltac:(lia));lia|exact R].
Qed.
Theorem all_depths d : 3<=d -> DepthInv d.
Proof.
 intro K. induction K.
 - exact (conj (lin3e445_stride.all_depths 3 (le_n 3)) start_span).
 - exact (depth_successor _ K IHK).
Qed.
