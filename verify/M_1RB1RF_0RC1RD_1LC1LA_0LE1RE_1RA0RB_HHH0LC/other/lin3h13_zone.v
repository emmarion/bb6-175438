From L3 Require lin3e306_descend lin3e306_gap.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import Bool List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e227_relay lin3e281_clear lin3e20_zone lin3e279_rows lin3e242_limit lin3e242_fall lin3e240_guard lin3e299_loose lin3e306_contact lin3e539_unwind lin3e233_train lin3e233_mark lin3h09_down lin3h09_side lin3h11_token lin3h12_route lin3e38_lvl lin3e42_fast lin3e288_class lin3e525_tick lin3e526_stop lin3e537_cross lin3e540_cross lin3e582_path lin3h12_token lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma last_all (Q:Z->Prop) l d : Forall Q l -> Q d -> Q (last l d).
Proof. intros F D. induction F as [|x l A F IH];[exact D|]. destruct l;[exact A|exact IH]. Qed.
Lemma short_cap ka : 3<=ka -> forall ds d row t r i,
 dP d=PL ka i -> lin3e582_path.shortPath d ds row t r -> capT (d::ds) (row::t) r.
Proof.
 intro K. induction ds as [|e es IH];intros d [[[rs G] [g|]] [gf|]] t r i E H;try contradiction.
 - destruct H as [(Sc & _ & Ro & T0) L]. destruct t;[|contradiction].
   cbn in L. destruct L as (_ & (_ & Sh)).
   destruct Sc as ((Lv & _ & (_ & Te)) & _ & Out). destruct Ro as (Hit & _).
   cbn [capT]. split;[rewrite E;exact (regA_PL ka i K)|]. split;[|split;[exact Hit|]].
   + rewrite <-Out. unfold lastPaid. pose proof (max_width d Lv) as W.
     apply (last_all (fun x=>4*x<=4^Z.of_nat (dP d))%Z).
     * refine (Forall_impl _ _ Te). intros a (A & _). clear - A W. lia.
     * apply Z.pow_nonneg. lia.
   + clear - Sh T0. lia.
 - destruct H as [_ L]. destruct t as [|z zs];[contradiction|]. destruct L as [E2 U].
   cbn [capT]. apply (IH e z zs _ (S i));[rewrite E2,E;reflexivity|exact U].
Qed.
Lemma descend_band P ds ss r C x v : lin3e540_cross.descend P ds ss r C x v ->
 RegA C /\ (0<=x)%Z /\ (4*x<=4^Z.of_nat C)%Z.
Proof.
 intro D. induction D as [w x v A L _|w ds ss r rs G g gf C x v row _ _ IH].
 - destruct (lone_range w x L) as (_ & B & C0). exact (conj A (conj B C0)).
 - exact IH.
Qed.
Inductive testAtD (P:nat) (r:Z) : bool -> nat -> nat -> list lev -> bool -> nat -> nat -> list lev -> Prop :=
| riseD death s g z w : Rise P r z w -> testAtD P r death s g z death s g w
| stopD d ds row ss p b :
   let j:=lin3e279_rows.child_size (d::ds) in
   dP d=P -> lin3e526_stop.stops d ds row ss r -> scales3 j p ->
   testAtD P r true (S (S p)) b (zoneT (d::ds) (row::ss) [])
     false (3+z3 j p) (gapT (d::ds) (row::ss) r p b)
     (zoneT (d::ds) (cleared (d::ds) (row::ss) r (Z.to_N (tokT (d::ds) (row::ss) r p))) [])
| touchD ds ss C x v p g :
   let q:=PEof C in
   let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
   let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
   lin3e540_cross.descend P ds ss r C x v -> scales4 q p ->
   testAtD P r false (S p) g (zoneT ds ss [loose C v])
     true (finalSize q p) (Z.to_nat (rest4 q p D g)) (refill ds ss r (Z.to_nat (credit4 q p D B))).
Lemma test_route P r a s g z b e h w : testAtD P r a s g z b e h w -> routeAtD P r a s g z b e h w.
Proof.
 intros [death s0 g0 z0 w0 U|d ds row ss p b0 j E H S0a|ds ss C x v p g0 q D B Dr Sc].
 - exact (ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ U)).
 - exact (exitD _ _ _ _ _ _ _ _ E (previous_short _ _ _ _ _ H) S0a).
 - exact (frozenD _ _ _ _ _ _ _ _ _ (descend_sound _ _ _ _ _ _ _ Dr) Sc).
Qed.
Fixpoint testActionsD P (f:nat->Z) u k a s g z b e h w : Prop :=
 match k with
 | 0=>a=b /\ s=e /\ g=h /\ z=w
 | S l=>exists a1 s1 g1 z1, testAtD P (f u) a s g z a1 s1 g1 z1 /\
      testActionsD P f (S u) l a1 s1 g1 z1 b e h w
 end.
Lemma tests_route P f k : forall u a s g z b e h w,
 testActionsD P f u k a s g z b e h w -> routeActionsD P f u k a s g z b e h w.
Proof.
 induction k as [|k IH];intros u a s g z b e h w T;[exact T|].
 destruct T as (a1 & s1 & g1 & z1 & St & T). exists a1,s1,g1,z1.
 exact (conj (test_route _ _ _ _ _ _ _ _ _ _ St) (IH _ _ _ _ _ _ _ _ _ T)).
Qed.
Lemma upper_row ka : upperP ka=PL ka 1. Proof. reflexivity. Qed.
Theorem exit_capS n Fb Q d ds row t c p b r :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p ->
 paidG p<=b -> (16*p4 f<=Z.of_nat b)%Z ->
 lin3e582_path.shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b r Q (zoneT (d::ds) (row::t) []) c ->
 (2<=tokT (d::ds) (row::t) rr p<=4*p4 f)%Z.
Proof.
 intros ka rr f E Sc Paid High H Far.
 assert (K:3<=ka) by (unfold ka,level;lia).
 exact (exit_cap n Fb Q d ds row t c p b r E Sc Paid High H
   (short_cap ka K ds d row t rr 1 (eq_trans E (upper_row ka)) H) Far).
Qed.
Theorem frozen_capS n Fb death s g tail Q ds ss C x v c p :
 let ka:=level n in let q:=PEof C in
 let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
 let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
 scales4 q p ->
 lin3e540_cross.descend (upperP ka) ds ss (balanceAt ka (17+8*Q) (2+2*Q)) C x v ->
 irrFar n Fb death s g tail Q (zoneT ds ss [loose C v]) c ->
 (credit4 q p D B<=11*p4 (finalSize q p))%Z.
Proof.
 intros ka q D B Sc De Far.
 destruct (descend_band _ _ _ _ _ _ _ De) as (A & X0 & X1).
 exact (frozen_cap n Fb death s g tail Q ds ss C x v c p A X0 X1 Sc (descend_sound _ _ _ _ _ _ _ De) Far).
Qed.
