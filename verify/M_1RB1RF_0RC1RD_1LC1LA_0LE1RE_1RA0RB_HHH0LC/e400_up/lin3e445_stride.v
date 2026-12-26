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
From L3 Require Import lin3e221_loop lin3e445_root lin3e445_loop lin3e323_stride lin3e255_depth.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ready_root n irr v A (b:nat->nat) q :=
 0<b (q+1)<=b q /\ root_budget n irr A q /\ root_price (level n) irr v A q (b (q+1)).
Definition RootSpanBoth p :=
 forall n irr l v A (b:nat->nat) Q c t,
 2<=A -> 0<t<=p ->
 (forall q, Q<=q<Q+t -> ready_root n irr v A b q) ->
 RootBoth n irr l v A Q (b Q) c ->
 exists dst, c -[tm]->+ dst /\ RootBoth n irr l v A (Q+t) (b (Q+t)) dst.
Local Opaque RootBoth ready_root.
Lemma start_span : RootSpanBoth 1.
Proof.
 intros n irr l v A b Q c t B T G R. assert (t=1) by lia. subst t.
 destruct (G Q ltac:(lia)) as [P [U F]].
 exact (root_repeat n irr l v A Q (b Q) c (b (Q+1)) B P U F R).
Qed.
Lemma double_span p : 0<p -> RootSpanBoth p -> RootSpanBoth (p+p).
Proof.
 intros P Law n irr l v A b Q c t B T G R.
 destruct (le_dec t p) as [L|L].
 - exact (Law n irr l v A b Q c t B ltac:(lia) G R).
 - destruct (Law n irr l v A b Q c p B ltac:(lia) (fun q H=>G q ltac:(lia)) R)
    as (mid & M & F).
   destruct (Law n irr l v A b (Q+p) mid (t-p) B ltac:(lia) (fun q H=>G q ltac:(lia)) F)
    as (dst & J & E).
   replace (Q+p+(t-p)) with (Q+t) in E by lia.
   exists dst. exact (conj (progress_trans _ _ _ _ M J) E).
Qed.
Definition DepthInv d := lin3e323_stride.DepthInv d /\ RootSpanBoth (turns d).
Theorem depth_successor d : 3<=d -> DepthInv d -> DepthInv (S d).
Proof.
 intros K [H R]. split;[exact (lin3e323_stride.depth_successor d K H)|].
 rewrite double_turns by exact K. apply double_span;[unfold turns;pose proof (Nat.pow_nonzero 2 (d-3) ltac:(lia));lia|exact R].
Qed.
Theorem all_depths d : 3<=d -> DepthInv d.
Proof.
 intro K. induction K.
 - exact (conj (lin3e323_stride.all_depths 3 (le_n 3)) start_span).
 - exact (depth_successor _ K IHK).
Qed.
