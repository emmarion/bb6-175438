From L3 Require lin3e223_place lin3e257_forget lin3e257_measured lin3e259_index lin3e27_geo lin3e288_reserve lin3e38_k2 lin3e504_hist lin3e540_blocks lin3e541_weight lin3e542_clock lin3e542_step lin3e544_head lin3e544_restore lin3e551_move lin3e551_read.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e288_reserve.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_forget lin3e257_measured lin3e259_index lin3e504_hist lin3e223_place lin3e544_head lin3e544_restore lin3e540_blocks lin3e542_clock lin3e542_step lin3e541_weight lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e551_move.
Local Open Scope nat_scope.
Definition sight ka Q z : input := (due ka Q,visible z).
Definition fundedHead ka w := rich (upperP ka) (snd (fst (fst (visible w)))).
Lemma sight_step ka Q z w : 6<=ka -> sent ka Q z w ->
 sight ka (S Q) w=moveR (lowD ka 3) (sight ka Q z).
Proof.
 intros K [Y _]. unfold sight,moveR. cbn [fst snd]. f_equal.
 - change (due ka (S Q)=(lam2*due ka Q+kap2K ka)%Z). exact (due_step ka Q K).
 - exact Y.
Qed.
Local Opaque due moveR.
Lemma sight_path ka Q q a p z b e w d :
 6<=ka -> 4<=Q -> schedule ka Q q a p z b e w ->
 rootShape ka Q z -> phaseAt ka Q a p z d ->
 sight ka (Q+q) w=atR (lowD ka 3) q (sight ka Q z).
Proof.
 intros K B T. revert Q a p z d B T.
 induction q as [|q IH];intros Q a p z d B T R D.
 - destruct T as (_ & _ & ->). rewrite Nat.add_0_r. reflexivity.
 - destruct T as (g & h & t & V & U).
   replace (Q+S q) with (S Q+q) by lia.
   rewrite (IH (S Q) g h t (d+touchCount a g) ltac:(lia) U (visit_root _ _ _ _ _ _ _ _ K V R)
     (proj1 (phase_step _ _ _ _ _ _ _ _ _ V D))).
   rewrite (sight_step _ _ _ _ K (sent_visit _ _ _ _ _ _ _ _ _ K B V R D)).
   unfold atR. rewrite Nat.iter_succ_r. reflexivity.
Qed.
Theorem funded_four ka Q a p z b e w d :
 6<=ka -> 4<=Q -> Q mod 4=0 -> schedule ka Q 4 a p z b e w ->
 rootShape ka Q z -> phaseAt ka Q a p z d -> fundedHead ka w.
Proof.
 intros K B A T R D.
 destruct T as (f & h & t & V & g & i & y & U & l & j & v & W & m & k & s & X & _ & _ & ->).
 pose proof (visit_root _ _ _ _ _ _ _ _ K V R) as R1.
 pose proof (visit_root _ _ _ _ _ _ _ _ K U R1) as R2.
 pose proof (visit_root _ _ _ _ _ _ _ _ K W R2) as R3.
 pose proof (proj1 (phase_step _ _ _ _ _ _ _ _ _ V D)) as D1.
 pose proof (proj1 (phase_step _ _ _ _ _ _ _ _ _ U D1)) as D2.
 pose proof (proj1 (phase_step _ _ _ _ _ _ _ _ _ W D2)) as D3.
 apply (proj2 (sent_visit ka (S (S (S Q))) _ _ _ _ _ _ _ K ltac:(lia) X R3 D3)).
 rewrite (proj1 (root_visible _ _ _ R3)).
 unfold clockAt. symmetry. apply (Nat.mod_unique _ _ (Q/4));pose proof (Nat.div_mod Q 4 ltac:(lia));lia.
Qed.
