From L3 Require lin3e20_zone lin3e212_merge lin3e214_ceiling lin3e216_room lin3e306_contact lin3e306_descend lin3e306_gap lin3e371_end lin3e372_price lin3e38_sz lin3e39_sz lin3e42_fast lin3e521_scale lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_sz lin3e39_sz lin3e42_fast lin3e306_gap lin3e306_contact lin3e372_price lin3e371_end lin3e214_ceiling lin3e212_merge lin3e216_room lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi.
From L3 Require Import lin3e521_scale lin3e93_sweep.
Local Open Scope Z_scope.
Lemma point_bound P v h :
 let q:=PEof P in
 RegA P -> 0<=v -> 4*v<=4^Z.of_nat P ->
 p4 q<=2*deficit P v h -> Z.of_nat (contact_mass P v h)<=256*p4 q.
Proof.
 intros q A R U Low.
 pose proof (proj1 A) as H.
 pose proof (lin3e214_ceiling.ceiling P A v ltac:(pose proof (proj1 H);lia) U) as D.
 change (2*lin3e212_merge.debit P v<3*4^Z.of_nat q) in D.
 rewrite <-p4_eq in D. unfold deficit in Low.
 pose proof (L_A P H). pose proof (n_A P H). pose proof (A_big P H).
 pose proof (OGPE_R P H).
 pose proof (compare_p4 P q ltac:(unfold q,PEof;lia)) as B. rewrite (p4_eq P) in B.
 unfold contact_mass. rewrite Z2Nat.id by lia. lia.
Qed.
Definition reward C p x v :=
 let q:=PEof C in let h:=lin3e306_descend.left_gap C v in
 endToken q p (deficit C x h) (contact_mass C x h).
Lemma reward_cap C p x v : RegA C -> 0<=x -> 4*x<=4^Z.of_nat C ->
 spacing C p -> contact_info C x v -> reward C p x v<=16*p4 (dbHeight C p).
Proof.
 intros R A B [L H] [[D _] _].
 unfold reward. apply end_limit;[exact L|exact H|exact D|exact (point_bound C x _ R A B D)].
Qed.
