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
From L3 Require Import lin3e221_loop lin3e323_base lin3e323_relay lin3e255_depth lin3e318_depth.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ready_at n N v A (b:nat->nat) q :=
 0<b (q+1)<=b q /\ budget n N A q /\ front_cost (level n) v A q (b (q+1)).
Definition RootSpan p :=
 forall n N l v A (b:nat->nat) Q c t,
 2<=A -> 0<t<=p ->
 (forall q, Q<=q<Q+t -> ready_at n N v A b q) ->
 RootInv n N l v A Q (b Q) c ->
 exists dst, c -[tm]->+ dst /\ RootInv n N l v A (Q+t) (b (Q+t)) dst.
Local Opaque RootInv ready_at.
Lemma span_one : RootSpan 1.
Proof.
 intros n N l v A b Q c t B T G R. assert (t=1) by lia. subst t.
 destruct (G Q ltac:(lia)) as [P [U F]].
 exact (root_turn n N l v A Q (b Q) c (b (Q+1)) B P U F R).
Qed.
Lemma span_double p : 0<p -> RootSpan p -> RootSpan (p+p).
Proof.
 intros P Law n N l v A b Q c t B T G R.
 destruct (le_dec t p) as [L|L].
 - exact (Law n N l v A b Q c t B ltac:(lia) G R).
 - destruct (Law n N l v A b Q c p B ltac:(lia) (fun q H=>G q ltac:(lia)) R)
    as (mid & M & F).
   destruct (Law n N l v A b (Q+p) mid (t-p) B ltac:(lia) (fun q H=>G q ltac:(lia)) F)
    as (dst & J & E).
   replace (Q+p+(t-p)) with (Q+t) in E by lia.
   exists dst. exact (conj (progress_trans _ _ _ _ M J) E).
Qed.
Definition DepthInv d := lin3e318_depth.DepthInv d /\ RootSpan (turns d).
Theorem depth_successor d : 3<=d -> DepthInv d -> DepthInv (S d).
Proof.
 intros K [H R]. split;[exact (lin3e318_depth.depth_successor d K H)|].
 rewrite double_turns by exact K. apply span_double;[unfold turns;pose proof (Nat.pow_nonzero 2 (d-3) ltac:(lia));lia|exact R].
Qed.
Theorem all_depths d : 3<=d -> DepthInv d.
Proof.
 intro K. induction K.
 - exact (conj (lin3e318_depth.all_depths 3 (le_n 3)) span_one).
 - exact (depth_successor _ K IHK).
Qed.
