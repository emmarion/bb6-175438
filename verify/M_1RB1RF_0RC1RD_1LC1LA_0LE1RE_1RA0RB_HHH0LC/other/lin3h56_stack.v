From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_chain lin3e570_ready lin3e583_block lin3h53_stack lin3h56_fact.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e42_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e583_block lin3e570_chain lin3e570_ready lin3e565_seed lin3h53_stack lin3h56_fact.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma cover_shiftD c P f f' k u u' a p y z :
 (forall i, i<=k -> f (u+i)=f' (u'+i)) ->
 coveredD c P f (u+k) u a p y z -> coveredD c P f' (u'+k) u' a p y z.
Proof.
 intros E C q a1 j g t L A. rewrite <-(E q ltac:(lia)). apply (C q a1 j g t ltac:(lia)).
 apply (actions_shiftD P f' f q u' u);[|exact A]. intros i Hi. symmetry. apply E. lia.
Qed.
Fixpoint linkedC (l:rowsT) (P0:nat) (f0:nat->Z) (u0 q:nat) : Prop :=
 match l with
 | [] => True
 | (d,r,h)::l' => RegA (dP d) /\ (forall i, i<=h+cnt l' q -> routePaid d r i) /\ botP l' P0=Pnx (dP d) /\
    (forall i, i<=cnt l' q -> botF l' f0 (botU l' u0+i)=childClock d r (h+i)) /\ linkedC l' P0 f0 u0 q
 end.
Theorem stack_coverD (l:rowsT) : forall c P0 f0 u0 M z t a p y,
 linkedC l P0 f0 u0 M -> stackOver l z t ->
 coveredD c (botP l P0) (botF l f0) (botU l u0+cnt l M) (botU l u0) a p y z ->
 coveredD c P0 f0 (u0+M) u0 a p y t.
Proof.
 induction l as [|[[d r] h] l IH];intros c P0 f0 u0 M z t a p y Lk St C.
 - cbn in St. subst z. exact C.
 - destruct Lk as (RA & Pay & EP & Ein & Lk). destruct St as (y0 & O & St).
   cbn [botP botF botU cnt] in C.
   apply (IH c P0 f0 u0 M y0 t a p y Lk St). rewrite EP.
   apply (cover_shiftD c (Pnx (dP d)) (childClock d r) (botF l f0) (cnt l M) h (botU l u0)).
   { intros i Hi. symmetry. exact (Ein i Hi). }
   apply (cover_childD d r c (thirdDate h+4*cnt l M) (h+cnt l M) h a p y z y0 RA
     ltac:(unfold thirdDate;lia) Pay O C).
Qed.
Lemma linkedC_linked (l:rowsT) P0 f0 u0 q : linkedC l P0 f0 u0 q -> linked l P0 f0 u0 q.
Proof.
 induction l as [|[[d r] h] l IH];[exact (fun H=>H)|].
 intros (RA & Pay & EP & Ein & Lk). exact (conj RA (conj Pay (conj EP (conj (fun i Hi=>Ein i (Nat.lt_le_incl _ _ Hi)) (IH Lk))))).
Qed.
Lemma stack_snoc (l:rowsT) d r h : forall z t v,
 stackOver l z t -> overRow d r h t v -> stackOver (l++[(d,r,h)]) z v.
Proof.
 induction l as [|[[d1 r1] h1] l IH];intros z t v St O.
 - cbn in St. subst z. exists v. exact (conj O eq_refl).
 - destruct St as (y & O1 & St). exists y. exact (conj O1 (IH y t v St O)).
Qed.
