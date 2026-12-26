From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e233_mark lin3e233_train lin3e240_guard lin3e242_fall lin3e242_limit lin3e279_rows lin3e281_clear lin3e299_loose lin3e306_contact lin3e306_descend lin3e306_gap lin3e41_tow lin3e537_drive lin3e539_unwind lin3e577_tick lin3e582_path lin3e93_sweep lin3h11_token lin3r_rules.
From Coq Require Import Bool List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e582_path lin3e281_clear lin3e20_zone lin3e279_rows lin3e233_train lin3e242_limit lin3e242_fall lin3e240_guard lin3e537_drive lin3e299_loose lin3e306_contact lin3e539_unwind lin3e233_mark lin3e577_tick lin3h11_token lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Lemma four_le a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma four_lt a b : a<b -> (4*p4 a<=p4 b)%Z.
Proof. intro H. pose proof (four_le (S a) b H) as M. rewrite !p4_eq in *. rewrite Nat2Z.inj_succ,Z.pow_succ_r in M by lia. exact M. Qed.
Inductive routeAtD (P:nat) (r:Z) : bool -> nat -> nat -> list lev -> bool -> nat -> nat -> list lev -> Prop :=
| ascendD death s g z w : goesUp P r z w -> routeAtD P r death s g z death s g w
| exitD d ds row ss p b :
   let j:=lin3e279_rows.child_size (d::ds) in
   dP d=P -> shortPath d ds row ss r -> scales3 j p ->
   routeAtD P r true (S (S p)) b (zoneT (d::ds) (row::ss) [])
     false (3+z3 j p) (gapT (d::ds) (row::ss) r p b)
     (zoneT (d::ds) (cleared (d::ds) (row::ss) r (Z.to_N (tokT (d::ds) (row::ss) r p))) [])
| frozenD ds ss C x v p g :
   let q:=PEof C in
   let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
   let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
   drives P ds ss r C x v -> scales4 q p ->
   routeAtD P r false (S p) g (zoneT ds ss [loose C v])
     true (finalSize q p) (Z.to_nat (rest4 q p D g)) (refill ds ss r (Z.to_nat (credit4 q p D B))).
Lemma route_orderD P r a s g z b e h w : routeAtD P r a s g z b e h w ->
 (s=e /\ g=h /\ a=b) \/ (s<e /\ a=negb b).
Proof.
 intros [death s0 g0 z0 w0 U|d ds row ss p b0 j E H S0a|ds ss C x v p g0 q D B Dr Sc].
 - left. auto.
 - right. unfold z3. split;[lia|reflexivity].
 - right. unfold finalSize. split;[lia|reflexivity].
Qed.
Fixpoint routeActionsD P (f:nat->Z) u k a s g z b e h w : Prop :=
 match k with
 | 0=>a=b /\ s=e /\ g=h /\ z=w
 | S l=>exists a1 s1 g1 z1, routeAtD P (f u) a s g z a1 s1 g1 z1 /\
      routeActionsD P f (S u) l a1 s1 g1 z1 b e h w
 end.
Lemma actions_orderD P f k : forall u a s g z b e h w,
 routeActionsD P f u k a s g z b e h w -> s<=e.
Proof.
 induction k as [|k IH];intros u a s g z b e h w T.
 - destruct T as (_ & -> & _). lia.
 - destruct T as (a1 & s1 & g1 & z1 & St & T).
   pose proof (route_orderD _ _ _ _ _ _ _ _ _ _ St). pose proof (IH _ _ _ _ _ _ _ _ _ T). lia.
Qed.
Lemma actions_joinD P f k : forall u m a s g z a1 s1 g1 z1 b e h w,
 routeActionsD P f u k a s g z a1 s1 g1 z1 -> routeActionsD P f (u+k) m a1 s1 g1 z1 b e h w ->
 routeActionsD P f u (k+m) a s g z b e h w.
Proof.
 induction k as [|k IH];intros u m a s g z a1 s1 g1 z1 b e h w A B.
 - destruct A as (-> & -> & -> & ->). rewrite Nat.add_0_r in B. exact B.
 - destruct A as (a2 & s2 & g2 & z2 & St & A). exists a2,s2,g2,z2. split;[exact St|].
   apply (IH (S u) m _ _ _ _ a1 s1 g1 z1);[exact A|]. replace (S u+k) with (u+S k) by lia. exact B.
Qed.
Section Run.
Variable St : nat -> bool -> nat -> nat -> list lev -> Q*tape -> Prop.
Variable P : nat.
Variable f : nat -> Z.
Variable ok : nat -> Prop.
Hypothesis step : forall J a s g z a1 s1 g1 z1 c, ok J ->
 routeAtD P (f J) a s g z a1 s1 g1 z1 -> (s<s1 -> (32*p4 s1<=Z.of_nat g)%Z) ->
 St J a s g z c ->
 exists dst, c -[tm]->* dst /\ St (S J) a1 s1 g1 z1 dst /\
  (s<s1 -> g1<=g /\ (Z.of_nat g-16*p4 s1<=Z.of_nat g1)%Z).
Theorem run_general k : forall J a s g z b e h w c g0,
 routeActionsD P f J k a s g z b e h w ->
 (forall i, J<=i<J+k -> ok i) ->
 (38*p4 e<=Z.of_nat g0)%Z -> (Z.of_nat g0-24*p4 s<=Z.of_nat g)%Z -> g<=g0 ->
 St J a s g z c ->
 exists dst, c -[tm]->* dst /\ St (J+k) b e h w dst /\
  (Z.of_nat g0-24*p4 e<=Z.of_nat h)%Z /\ h<=g.
Proof.
 induction k as [|k IH];intros J a s g z b e h w c g0 A Ok Res Inv Le Y.
 - destruct A as (-> & -> & -> & ->). exists c. rewrite Nat.add_0_r.
   exact (conj (evstep_refl _ _) (conj Y (conj Inv (le_n _)))).
 - destruct A as (a1 & s1 & g1 & z1 & V & A).
   pose proof (actions_orderD _ _ _ _ _ _ _ _ _ _ _ _ A) as Ord.
   pose proof (four_le _ _ Ord) as M.
   assert (Pay:s<s1 -> (32*p4 s1<=Z.of_nat g)%Z).
   { intro L. pose proof (four_lt _ _ L). lia. }
   destruct (step J a s g z a1 s1 g1 z1 c (Ok J ltac:(lia)) V Pay Y) as (mid & Run & Y1 & Gap).
   assert (G1:(Z.of_nat g0-24*p4 s1<=Z.of_nat g1)%Z /\ g1<=g).
   { destruct (route_orderD _ _ _ _ _ _ _ _ _ _ V) as [(-> & -> & _)|(L & _)].
     - split;[exact Inv|lia].
     - destruct (Gap L) as (G1 & G2). pose proof (four_lt _ _ L). split;lia. }
   destruct G1 as (G1 & G2).
   destruct (IH (S J) a1 s1 g1 z1 b e h w mid g0 A ltac:(intros i Hi;apply Ok;lia) Res G1 ltac:(lia) Y1)
     as (dst & Run2 & Y2 & Inv2 & Le2).
   exists dst. split;[exact (evstep_trans _ _ _ _ Run Run2)|].
   replace (J+S k) with (S J+k) by lia. split;[exact Y2|]. split;[exact Inv2|lia].
Qed.
End Run.
Local Opaque goesUp lin3h05_origin.roomAtO.
