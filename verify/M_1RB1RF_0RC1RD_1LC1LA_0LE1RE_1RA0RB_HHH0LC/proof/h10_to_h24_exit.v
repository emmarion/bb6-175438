(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e234_to_h08_back
 e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e30_to_e40_chk e38_to_e579_speed e39_to_w08_pow e491_to_e706_join
 e499_to_e512_hit e536_to_e564_small e544_to_h24_row e558_to_h89_step e570_to_e617_path e577_to_h36_gate e610_to_h07_all e639_to_h12_origin
 e645_to_x17_dig h09_to_h50_depth h20_to_h30_restart.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3h10_route.
Import lin3e221_loop lin3e227_relay lin3h05_origin.
Notation lineT ka J := (balanceAt ka (17+8*J) (2+2*J)) (only parsing).
Lemma lineT_point n J : lineT (level n) J=balanceAt (level n) (indexO true J) (countO true J).
Proof. reflexivity. Qed.
Local Opaque roomAtO.
End lin3h10_route.

Module lin3h13_start.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e279_rows lin3e233_train lin3e242_limit lin3e213_train lin3h09_frozen lin3h09_down lin3h09_side
 lin3h10_route lin3h11_token lin3h07_all lin3h07_free lin3h05_origin lin3h12_route lin3e93_sweep.
Local Opaque lin3e577_tick.goesUp roomAtO.
Theorem stepY n Fb tail Q a s g z a1 s1 g1 z1 c :
 let ka:=level n in
 (Q<first_dateO true ka -> 1<=Q) /\ roomAtO true n Q ->
 routeAtD (upperP ka) (lineT ka Q) a s g z a1 s1 g1 z1 -> (s<s1 -> (32*p4 s1<=Z.of_nat g)%Z) ->
 irrFar n Fb a s g tail Q z c ->
 exists dst, c -[tm]->* dst /\ irrFar n Fb a1 s1 g1 tail (S Q) z1 dst /\
  (s<s1 -> g1<=g /\ (Z.of_nat g-16*p4 s1<=Z.of_nat g1)%Z).
Proof.
 intros ka (Young & Room) V Pay Far.
 destruct V as [death s g z w U|d ds row ss p b j E H S0a|ds ss C x v p g q D B Dr Sc].
 - destruct Far as (F & R & Side & Free). rewrite <-free_true in Free.
   pose proof (free_upO true n Fb R Q z w c Young Room Free) as X.
   rewrite index_true,count_true in X. destruct (X U) as (dst & Run & A).
   exists dst. split;[exact (progress_evstep _ _ _ Run)|]. rewrite free_true in A.
   split;[exact (conj F (ex_intro _ R (conj Side A)))|]. intro L. lia.
 - unfold j in *. clear j. set (f0:=3+z3 (lin3e279_rows.child_size (d::ds)) p) in *. assert (L:S (S p)<f0) by (unfold f0,z3;lia). pose proof (Pay L) as Pay2. clear Pay. rename Pay2 into Pay.
   pose proof (paidG_eq p) as Pd. assert (Mo:=four_le p f0 ltac:(clear - L;lia)).
   pose proof (four_pos f0) as Po.
   assert (Paid:paidG p<=b) by (clear - Pd Mo Po Pay;lia).
   assert (High:(16*p4 f0<=Z.of_nat b)%Z) by (clear - Po Pay;lia).
   destruct (exit_stepT n Fb Q d ds row ss c p b tail E S0a Paid High Young Room H Far)
     as (dst & Low & Price & (_ & Le & Lo) & Move & A).
   exists dst. split;[exact (progress_evstep _ _ _ Move)|]. split;[exact A|].
   intros _. split;[exact Le|]. change (Z.of_nat b-8*p4 f0<=Z.of_nat (gapT (d :: ds) (row :: ss) (lineT ka Q) p b))%Z in Lo. clear - Po Lo. lia.
 - assert (L:S p<finalSize q p) by (unfold finalSize;lia). specialize (Pay L).
   destruct Far as (F & R & Side & Free).
   destruct (frozen_round n Fb R Q ds ss C x v c p g tail Young Room Sc Pay F Dr Side Free)
     as (y & b & T & dst & (Ye & Yv) & (Be & Bv) & (Le & Lo) & Store & Move & A).
   fold q D B in Ye,Be. rewrite <-Ye,<-Be,!Nat2Z.id.
   exists dst. split;[exact (progress_evstep _ _ _ Move)|].
   split;[exact (conj F (ex_intro _ T (conj Store A)))|]. intros _. exact (conj Le Lo).
Qed.
Theorem scheduleY n Fb tail k Q a s g z b e h w c :
 let ka:=level n in
 (Q<first_dateO true ka -> 1<=Q) -> (0<k -> roomAtO true n (Q+k-1)) ->
 routeActionsD (upperP ka) (fun J=>lineT ka J) Q k a s g z b e h w ->
 (38*p4 e<=Z.of_nat g)%Z ->
 irrFar n Fb a s g tail Q z c ->
 exists dst, c -[tm]->* dst /\ irrFar n Fb b e h tail (Q+k) w dst /\
  (Z.of_nat g-24*p4 e<=Z.of_nat h)%Z /\ h<=g.
Proof.
 intros ka Q1 Room A Res Far.
 refine (run_general (fun J a s g z c=>irrFar n Fb a s g tail J z c) (upperP ka) (fun J=>lineT ka J)
   (fun J=>(J<first_dateO true ka -> 1<=J) /\ roomAtO true n J) _ k Q a s g z b e h w c g A _ Res _ (le_n _) Far).
 - intros J a0 s0 g0 z0 a1 s1 g1 z1 c0 Ok V Pay Y. exact (stepY n Fb tail J a0 s0 g0 z0 a1 s1 g1 z1 c0 Ok V Pay Y).
 - intros i Hi. split;[lia|]. apply (earlier_roomO true n i (Q+k-1));[lia|]. apply Room. lia.
 - pose proof (four_pos s). lia.
Qed.
End lin3h13_start.

Module lin3h13_zone.
Import lin3e221_loop lin3e223_place lin3e41_tow lin3e227_relay lin3e281_clear lin3e20_zone lin3e279_rows lin3e242_limit lin3e242_fall lin3e240_guard
 lin3e299_loose lin3e306_contact lin3e539_unwind lin3e233_train lin3e233_mark lin3h09_down lin3h09_side lin3h11_token lin3h12_route lin3e38_lvl
 lin3e42_fast lin3e288_class lin3e525_tick lin3e526_stop lin3e537_cross lin3e540_cross lin3e582_path lin3h12_token lin3e93_sweep.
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
End lin3h13_zone.

Module lin3h13_price.
Import lin3e221_loop lin3e223_place lin3e41_tow lin3e227_relay lin3e281_clear lin3e20_zone lin3e279_rows lin3h05_origin lin3e242_limit lin3e242_fall
 lin3e240_guard lin3e299_loose lin3e306_contact lin3e213_train lin3h09_frozen lin3e233_train lin3e233_mark lin3h09_down lin3h09_side lin3h11_token
 lin3e540_cross lin3e582_path lin3e560_gap lin3e571_last lin3e582_cap lin3h13_zone lin3e93_sweep.
Local Opaque tokT gapT cleared zoneT roomAtO.
Lemma band_exit z (tok:Z) (a:N) : a=Z.to_N tok -> (2<=a)%N ->
 (p4 (3+z)<=4*Z.of_N (a-2))%Z -> (tok<=4*p4 (3+z))%Z ->
 lin3e560_gap.strongPrice (S z) (Z.to_nat tok).
Proof.
 intros -> Low Lo Hi. unfold lin3e560_gap.strongPrice.
 change (3+z) with (S (S (S z))) in *. rewrite !fourS in *. pose proof (four_pos z). lia.
Qed.
Theorem exit_priced n Fb Q d ds row t c p b r :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let z:=z3 (child_size (d::ds)) p in
 let tok:=tokT (d::ds) (row::t) rr p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p ->
 paidG p<=b -> (16*p4 (3+z)<=Z.of_nat b)%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 lin3e582_path.shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b r Q (zoneT (d::ds) (row::t) []) c ->
 lin3e560_gap.strongPrice (S z) (Z.to_nat tok) /\
 lin3e571_last.lastPrice (S z) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (Z.to_N tok)) []).
Proof.
 intros ka rr z tok E Sc Paid High Young Room H Far.
 destruct (exit_stepT n Fb Q d ds row t c p b r E Sc Paid High Young Room H Far)
   as (dst & Low & _ & (Lo & _) & _).
 destruct (exit_capS n Fb Q d ds row t c p b r E Sc Paid High H Far) as (_ & Hi).
 assert (B:lin3e560_gap.strongPrice (S z) (Z.to_nat tok))
   by exact (band_exit z tok _ eq_refl Low Lo Hi).
 split;[exact B|]. apply lin3e582_cap.path_last;[exact H|exact B].
Qed.
Lemma band_frozen z e (y:Z) : e=S z -> (p4 e<=y)%Z -> (y<=11*p4 e)%Z ->
 lin3e560_gap.strongPrice z (Z.to_nat y).
Proof.
 intros -> Lo Hi. unfold lin3e560_gap.strongPrice. rewrite fourS in *. pose proof (four_pos z). lia.
Qed.
Theorem frozen_priced n Fb g tail Q ds ss C x v c p :
 let ka:=level n in let q:=PEof C in let e:=finalSize q p in
 let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
 let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 scales4 q p -> (32*p4 e<=Z.of_nat g)%Z ->
 lin3e540_cross.descend (upperP ka) ds ss (balanceAt ka (17+8*Q) (2+2*Q)) C x v ->
 irrFar n Fb false (S p) g tail Q (zoneT ds ss [loose C v]) c ->
 lin3e560_gap.strongPrice (S (p+q)) (Z.to_nat (credit4 q p D B)).
Proof.
 intros ka q e D B Young Room Sc Pay De Far.
 pose proof (frozen_capS n Fb false (S p) g tail Q ds ss C x v c p Sc De Far) as Hi.
 destruct Far as (F & R & Side & Free).
 destruct (frozen_round n Fb R Q ds ss C x v c p g tail Young Room Sc Pay F
    (descend_sound _ _ _ _ _ _ _ De) Side Free) as (y & b & T & dst & (Ye & Yv) & _).
 fold q D B in Ye. rewrite Ye in Yv.
 exact (band_frozen (S (p+q)) (finalSize q p) _ eq_refl Yv Hi).
Qed.
End lin3h13_price.

Module lin3h24_exit.
Import List Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3e93_sweep lin3e223_place lin3e227_relay lin3h05_origin lin3h09_side lin3h12_route
 lin3e582_path lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e281_clear lin3h09_down lin3h11_token lin3e213_train lin3e255_tick lin3e525_tick
 lin3h13_zone lin3h13_start lin3h13_price lin3h15_e505_step lin3h15_e505_pay lin3h16_e512_turn lin3h17_e512_turn lin3e558_action lin3e279_rows
 lin3e233_mark lin3e233_train lin3e560_gap lin3h22_values lin3h24_row lin3h24_nine.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Theorem exit_far n Fb tail Q d ds row ss p b c :
 let ka:=level n in let r:=balanceAt ka (17+8*Q) (2+2*Q) in
 let j:=child_size (d::ds) in let s1:=3+z3 j p in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 dP d=upperP ka -> carries d ds row ss r -> scales3 j p -> (32*p4 s1<=Z.of_nat b)%Z ->
 irrFar n Fb true (S (S p)) b tail Q (zoneT (d::ds) (row::ss) []) c ->
 exists dst, c -[tm]->* dst /\
  irrFar n Fb false s1 (gapT (d::ds) (row::ss) r p b) tail (S Q)
    (zoneT (d::ds) (cleared (d::ds) (row::ss) r (Z.to_N (tokT (d::ds) (row::ss) r p))) []) dst /\
  gapT (d::ds) (row::ss) r p b<=b /\ (Z.of_nat b-16*p4 s1<=Z.of_nat (gapT (d::ds) (row::ss) r p b))%Z /\
  strongPrice (S (z3 j p)) (Z.to_nat (tokT (d::ds) (row::ss) r p)).
Proof.
 intros ka r j s1 Young Room E Ca Sc Pay Far.
 pose proof (carries_stops _ _ _ _ _ Ca) as St.
 pose proof (stopD (upperP ka) r d ds row ss p b E St Sc) as T. cbv zeta in T. fold j in T. fold s1 in T.
 assert (L:S (S p)<s1) by (unfold s1,z3;lia).
 destruct (stepY n Fb tail Q true (S (S p)) b _ false s1 _ _ c (conj Young Room) (test_route _ _ _ _ _ _ _ _ _ _ T) (fun _=>Pay) Far)
   as (dst & Run & Far2 & Gp).
 destruct (Gp L) as [Le Lo].
 pose proof (paidG_eq p) as Pd. assert (Mo:=four_le p s1 ltac:(clear - L;lia)). pose proof (four_pos s1) as Po.
 assert (Paid:paidG p<=b) by (clear - Pd Mo Po Pay;lia).
 assert (High:(16*p4 (3+z3 j p)<=Z.of_nat b)%Z) by (fold s1;clear - Po Pay;lia).
 pose proof (exit_priced n Fb Q d ds row ss c p b tail E Sc Paid High Young Room (previous_short _ _ _ _ _ St) Far) as Pr.
 cbv zeta in Pr. fold ka r j in Pr.
 exists dst. split;[exact Run|]. split;[exact Far2|]. split;[exact Le|]. split;[exact Lo|exact (proj1 Pr)].
Qed.
Lemma amount_four ka : @amountAt true ka 4=
 lin3e525_tick.further (upperP ka) (@lin3h15_e505_pay.exitPay true ka 27 14) (@lin3h16_e507_seq.fee true ka 12)
   (@lin3h16_e512_turn.far true ka 12 (@lin3h17_e512_turn.refund true ka 10)).
Proof. unfold amountAt. reflexivity. Qed.
Lemma both_carry ka (tok:nat) e h G :
 6<=ka -> dP e=Pnx (upperP ka) ->
 fullRow (root ka h h 3) (@lin3h15_e504_hist.due true ka 27) (@lin3h15_e504_class.writes true ka 27 14) (@lin3h16_e507_seq.fee true ka 12) (@lin3h16_e512_turn.far true ka 12 G) ->
 G=@lin3h17_e512_turn.refund true ka 10 ->
 carries e [] (rowTwoState ka tok) [] (@amountAt true ka 4) ->
 carries (root ka h h 3) [e] (@frame true ka 27 (@lin3h16_e512_turn.lastRow true ka 12 G)) [rowTwoState ka tok] (@lin3h15_e504_hist.due true ka 27).
Proof.
 intros K E F EG C2. rewrite (@lin3h16_e512_turn.last_shape true). cbn [frame carries].
 split;[reflexivity|]. split;[exact F|]. split;[exact E|].
 change (dP (root ka h h 3)) with (upperP ka). unfold lin3e525_tick.lastPaid.
 rewrite (@last_out true ka 27 14 K ltac:(lia)). subst G. rewrite amount_four in C2. exact C2.
Qed.
End lin3h24_exit.
