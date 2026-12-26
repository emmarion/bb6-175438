From L3 Require lin3e257_budget lin3e257_counts lin3e257_forget lin3e257_jump lin3e257_peak lin3e258_scale lin3e259_index lin3e263_scheme lin3e287_limit lin3e287_orbit lin3e288_class lin3e288_group lin3e288_lifts lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e258_scale lin3e257_counts lin3e263_scheme lin3e257_jump lin3e257_peak lin3e287_orbit lin3e287_limit lin3e288_lifts lin3e288_class lin3e288_group.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition endpoints d q r v :=
 (sizeTest d (jumpR d r v (4*q-1))<=dM d)%Z /\ collision d (jumpR d r v 3).
Lemma first_price d q r v : 0<q -> prices d q r v -> endpoints d q r v.
Proof. intros Q [P H]. exact (conj P (H 0 Q)). Qed.
Local Opaque lin3e273_local.payable sizeTest atR jumpR valid_exit collision.
Theorem endpoint_prices d e s r u mode Q q :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 clockAt Q=0 -> 0<q -> regular d -> gates d ->
 (prices d q r (brief s) <-> endpoints d q r (brief s)).
Proof.
 intros D E K J H R B A C P W F.
 split;[apply first_price;exact P|].
 pose proof (input_nonneg _ _ _ D H R) as N.
 pose proof (proj1 (proj2 D)) as L.
 assert (Z0:phaseR (brief s)=0) by exact (eq_trans (proj1 (proj2 A)) C).
 intros [M I0]. rewrite jump_exact in M,I0 by exact L.
 apply (proj1 (price_equiv d r (brief s) q L N Z0 P)).
 assert (All:forall k,k<=4*q -> row_paid d r (brief s) k).
 { induction k as [|k IH];intros G i U;[lia|].
   specialize (IH ltac:(lia)).
   destruct (Nat.eq_dec i k) as [->|V];[|exact (IH i ltac:(lia))].
   assert (Cap:forall t,t<=k -> (sizeTest d (atR d t (r,brief s))<=dM d)%Z)
     by (intros t Y;exact (Z.le_trans _ _ _ (peak d (r,brief s) t (4*q-1) L N ltac:(lia)) M)).
   apply pay_split. split;[exact (Cap k (le_n _))|].
   apply at_collision. rewrite phase_at,Z0,Nat.add_0_l. intro X.
   assert (Bounds:forall t,t<=k -> valid_exit d (sizeTest d (atR d t (r,brief s)))).
   { intros t T.
     destruct (orbit d e s r u mode Q t D E K J H R B A C (fun j Y=>IH j ltac:(lia)))
       as (a & V & Y & _ & _ & Z1).
     specialize (Cap t T). set (p:=atR d t (r,brief s)) in *.
     rewrite (surjective_pairing p),<-Z1 in Cap |- *. exact (valid_size _ _ _ D V Y Cap). }
   pose proof (Nat.div_mod k 4 ltac:(lia)).
   destruct (k/4) as [|j] eqn:Eq.
   - replace k with 3 by lia. exact I0.
   - assert (T:4*S j+3=k) by lia.
     rewrite <-T. apply next_collision;try assumption.
     + intros t Y. exact (Bounds t ltac:(lia)).
     + exact (proj2 (proj1 (pay_split _ _) (IH (4*j+3) ltac:(lia)))).
 }
 exact (All _ (le_n _)).
Qed.
