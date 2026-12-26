From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e578_idle lin3e223_place lin3e257_forget lin3e257_measured lin3e540_touch lin3e544_head lin3e544_move lin3e546_gate lin3e551_path lin3e551_stamp lin3e558_action lin3e558_idle lin3e577_path.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma idle_end k Q q z :
 6<=k -> rootShape k Q z -> (forall i,Q<=i<Q+q -> rootLimit k i) -> Q mod 4+q<=3 -> rootStock k z ->
 exists w, List.tl w=List.tl z /\ rootShape k (Q+q) w /\
   sight k (Q+q) w=atR (lowD k 3) q (sight k Q z) /\
   (forall b e,wideActions (upperP k) (atDate k) Q q b e z b e w) /\ rootStock k w.
Proof.
 intros K. revert Q z. induction q as [|q IH];intros Q z A L M H.
 - exists z. rewrite Nat.add_0_r. split;[reflexivity|]. split;[exact A|].
   split;[reflexivity|]. split;[intros;repeat split|exact H].
 - destruct (idle_head _ _ _ K A (L Q ltac:(lia)) ltac:(lia) H)
     as (v & R & F & E).
   assert (J:S Q mod 4=Q mod 4+1).
   { symmetry. apply (Nat.mod_unique _ _ (Q/4));pose proof (Nat.div_mod Q 4 ltac:(lia));lia. }
   replace (Q+S q) with (S Q+q) in * by lia.
   destruct (IH (S Q) v (root_rise _ _ _ _ _ K eq_refl R A) (fun i B=>L i ltac:(lia)) ltac:(lia) F) as (w & Y & B & P & T & S0).
   exists w. split;[now rewrite Y|]. split;[exact B|]. split.
   + rewrite P,(sight_step _ _ _ _ K (sent_rise _ _ _ _ _ K eq_refl R A)). apply after_move.
   + split;[|exact S0]. intros b e. exists b,e,v. exact (conj (or_introl (onward _ _ b e _ _ R)) (T b e)).
Qed.
