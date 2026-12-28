(* 52 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e112_to_e216_room e126_to_e402_gate
 e131_to_f79_base e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e206_to_e482_bill e206_to_e618_low
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e22_to_e57_ev e237_to_xx0_contact e242_to_f44_endv
 e252_to_e620_drop e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow
 e407_to_e490_ten e488_to_e607_rise e494_to_h10_route e50_to_e87_run e516_to_e581_gate e522_to_e596_marker e53_to_e231_rear e540_to_e559_prefix
 e558_to_e583_call e572_to_e595_depth e74_to_e96_ind e77_to_e98_inst e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range
 e93_to_e191_boundary e9_to_e16_pi r_to_t_count.
From L3 Require lin3v09_head.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h12_route.
Import Individual62 lin3r_rules lin3e41_tow lin3e526_stop lin3e281_clear lin3e20_zone lin3e279_rows lin3e233_train lin3e242_limit lin3e242_fall
 lin3e240_guard lin3e537_drive lin3e299_loose lin3e306_contact lin3e539_unwind lin3e233_mark lin3e577_tick lin3h11_token lin3e93_sweep lin3e42_fast
 lin3e560_gap.
Local Open Scope nat_scope.
Lemma four_le a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma four_lt a b : a<b -> (4*p4 a<=p4 b)%Z.
Proof. intro H. pose proof (four_le (S a) b H) as M. rewrite !p4_eq in *. rewrite Nat2Z.inj_succ,Z.pow_succ_r in M by lia. exact M. Qed.
(* A route step records its new configuration and a price condition.
   Lifting it through another row preserves that condition. *)
Inductive pricedD (P:nat) (r:Z) :
 bool -> nat -> nat -> list lev -> bool -> nat -> nat -> list lev -> Prop -> Prop :=
| riseD death s g z w : goesUp P r z w -> pricedD P r death s g z death s g w True
| exitD d ds row ss p b :
   let j:=lin3e279_rows.child_size (d::ds) in
   dP d=P -> shortPath d ds row ss r -> scales3 j p ->
   pricedD P r true (S (S p)) b (zoneT (d::ds) (row::ss) [])
     false (3+z3 j p) (gapT (d::ds) (row::ss) r p b)
     (zoneT (d::ds) (cleared (d::ds) (row::ss) r (Z.to_N (tokT (d::ds) (row::ss) r p))) [])
     (strongPrice (S (z3 j p)) (Z.to_nat (tokT (d::ds) (row::ss) r p)))
| frozenD ds ss C x v p g :
   let q:=PEof C in
   let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
   let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
   drives P ds ss r C x v -> scales4 q p ->
   pricedD P r false (S p) g (zoneT ds ss [loose C v])
     true (finalSize q p) (Z.to_nat (rest4 q p D g)) (refill ds ss r (Z.to_nat (credit4 q p D B)))
     (RegA C -> (0<=x)%Z -> (4*x<=4^Z.of_nat C)%Z ->
      strongPrice (S (p+q)) (Z.to_nat (credit4 q p D B))).

Definition routeAtD P r a s g z b e h w := exists Price, pricedD P r a s g z b e h w Price.
Lemma ascendD P r a s g z w : goesUp P r z w -> routeAtD P r a s g z a s g w.
Proof. intro U. exists True. exact (riseD _ _ _ _ _ _ _ U). Qed.

Lemma route_orderD P r a s g z b e h w : routeAtD P r a s g z b e h w ->
 (s=e /\ g=h /\ a=b /\ goesUp P r z w) \/ (s<e /\ a=negb b).
Proof.
 intros [Price [death s0 g0 z0 w0 U|d ds row ss p b0 j E H S0a|ds ss C x v p g0 q D B Dr Sc]].
 - left. repeat split;exact U.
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
Local Opaque goesUp.
End lin3h12_route.

Module lin3e614_run.
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e525_depth lin3e525_bridge lin3e525_relay lin3e540_touch lin3e583_pass lin3e614_free
 lin3e224_margin lin3e221_next lin3e368_origin lin3h05_origin.
Local Open Scope nat_scope.
Lemma earlier_roomO o n Q J : Q<=J -> roomAtO o n J -> roomAtO o n Q.
Proof. unfold roomAtO,margin,smallIndex,pairsO,indexO,countO. destruct o;cbn [origin];lia. Qed.
Theorem run_flatO o n Fb R Q h a p z b w c :
 roomAtO o n (Q+h-1) -> 0<h ->
 routeActions (upperP (level n)) (atDateO o (level n)) Q h a p z b p w ->
 freeAtO o n Fb R Q z c ->
 exists dst, c -[tm]->+ dst /\ freeAtO o n Fb R (Q+h) w dst.
Proof.
 intro L. refine (flat_steps _ _ (Q+h) (freeAtO o n Fb R) _ Q h a p z b w c (le_n _)).
 intros j t s v B F U.
 exact (free_stepO o n Fb R j t v s (earlier_roomO o n j (Q+h-1) ltac:(lia) L) F U).
Qed.
Theorem run_flat n Fb R Q h a p z b w c :
 lin3e525_relay.roomAt n (Q+S h) ->
 routeActions (upperP (level n)) (atDate (level n)) Q (S h) a p z b p w ->
 freeAt n Fb R Q z c ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (Q+S h) w dst.
Proof.
 intro L. exact (run_flatO false n Fb R Q (S h) a p z b w c
    (earlier_room n _ (Q+S h) (Nat.le_sub_l _ _) L) ltac:(lia)).
Qed.
End lin3e614_run.

Module lin3h07_free.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e583_pass lin3h05_origin.
Export lin3e614_run.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem free_actionsO o n Fb R Q h a p z b w c :
 roomAtO o n (Q+h-1) ->
 routeActions (upperP (level n)) (atDateO o (level n)) Q h a p z b p w ->
 freeAtO o n Fb R Q z c ->
 exists dst, c -[tm]->* dst /\ freeAtO o n Fb R (Q+h) w dst.
Proof.
 intros L T B. destruct h as [|h].
 - destruct T as (_ & _ & ->). exists c. rewrite Nat.add_0_r. split;[constructor|exact B].
 - destruct (run_flatO o n Fb R Q (S h) a p z b w c L ltac:(lia) T B) as (dst & D & E).
   exists dst. exact (conj (progress_evstep _ _ _ D) E).
Qed.
End lin3h07_free.

Module lin3e235_price.
Import lin3t_round lin3b1_jump lin3r20_round lin3e190_merge lin3e38_lvk lin3e213_train lin3e34_tr lin3e233_train lin3e233_mark lin3e233_middle lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem returned_large q p I b B a :
 let z:=z3 q p in let f:=(3+z)%nat in
 scales3 q p -> middle q I -> Z.of_nat b<=Z.of_nat B+p4 p ->
 Z.of_N a=5+Z.of_nat B+(-32*train3 p I-48+128*p4 z-Z.of_nat b)+
    lin3e190_merge.bias [] f tE ->
 p4 f<=4*Z.of_N (a-2).
Proof.
 intros z f H M D E.
 pose proof (proj2 (proj2 (train3_range _ _ _ H M))) as R. fold z in R.
 pose proof (proj2 (end3_price _ _ H)) as K. fold z in K.
 assert (F:5<=Z.of_nat z) by (unfold z,z3;destruct H;lia).
 pose proof (lin3e38_lvk.p4_lin z ltac:(lia)) as L. rewrite <-p4_eq in L.
 assert (Y:p4 f=64*p4 z).
 { change (p4 (S (S (S z)))=64*p4 z). rewrite !fourS. lia. }
 assert (G:lin3e190_merge.bias [] f tE= -4*Z.of_nat f-8).
 { unfold lin3e190_merge.bias,normal. cbn [baseF tlen tc length]. lia. }
 rewrite G in E.
 lia.
Qed.
End lin3e235_price.

Module lin3h12_token.
(* The last object and the measured child fit in one unit at the
   new width, in addition to the gap paid when entering the object. *)
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3e9_inv lin3e17_val lin3e25_body lin3e41_tow lin3e93_sweep lin3e107_cfold lin3e190_merge
 lin3e200_size lin3e212_upper lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e227_relay lin3e233_end lin3e233_mark lin3e233_middle
 lin3e233_pass lin3e233_train lin3e234_fall lin3e235_price lin3e247_paid lin3e279_rows lin3e281_clear lin3e38_lvk lin3e526_stop lin3e560_gap lin3e621_exit
 lin3e625_walk lin3h05_origin lin3h07_young lin3h09_down lin3h09_side lin3h10_exit lin3h11_token lin3m2_ahalf lin3r20_round.
Local Open Scope nat_scope.
Lemma last_mass q p B : scales3 q p -> (Z.of_nat B<=8*p4 q)%Z ->
 (Z.of_nat (B+olen1 (lastObj p (paidG p)))<=p4 p+p4 (z3 q p))%Z.
Proof.
 intros (A & J) Bound.
 pose proof (train_cost (dtsN (S (S p)))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (S (S p))) as C. rewrite <-p4_eq in C.
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (p4_lin q ltac:(lia)) as M. rewrite <-p4_eq in M.
 pose proof (compare_p4 (S (S (S (S q)))) (z3 q p) ltac:(unfold z3;lia)) as D.
 rewrite !fourS in D. pose proof (paidG_eq p).
 unfold lastObj. cbn [olen1]. rewrite Nat2N.id. lia.
Qed.
Theorem token_upper q p I B :
 scales3 q p -> lin3e233_middle.middle q I -> (Z.of_nat B<=8*p4 q)%Z ->
 (exitToken q p I B<=4*p4 (3+z3 q p))%Z.
Proof.
 intros H M U.
 pose proof (last_mass q p B H U) as O.
 pose proof (proj1 (proj2 (train3_range _ _ _ H M))) as T.
 assert (G:lin3e190_merge.bias [] (3+z3 q p) tE=(-4*Z.of_nat (3+z3 q p)-8)%Z).
 { unfold lin3e190_merge.bias,normal. cbn [lin3r20_round.baseF tlen tc length]. lia. }
 unfold exitToken. rewrite G.
 assert (F:p4 (3+z3 q p)=(64*p4 (z3 q p))%Z).
 { change (p4 (S (S (S (z3 q p))))=64*p4 (z3 q p))%Z. rewrite !fourS. lia. }
 pose proof (four_pos (z3 q p)). lia.
Qed.
Lemma amount5_bound q p b B :
 scales3 q p -> (Z.of_nat B<=8*p4 q)%Z ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 (Z.of_nat (amount5 p b B)<=p4 (size5 q p))%Z.
Proof.
 intros A C T. pose proof (last_mass q p B A C). pose proof (paidG_eq p).
 unfold amount5,size5. pose proof (four_pos (z3 q p)).
 change (3+z3 q p) with (S (S (S (z3 q p)))). rewrite !fourS. lia.
Qed.
Lemma exit_price q p I B a :
 scales3 q p -> lin3e233_middle.middle q I -> (Z.of_nat B<=8*p4 q)%Z ->
 Z.of_N a=exitToken q p I B -> strongPrice (S (z3 q p)) (Z.to_nat (exitToken q p I B)).
Proof.
 intros H M Bound Eq.
 pose proof (token_upper q p I B H M Bound) as Hi.
 pose proof (paidG_eq p) as PU.
 assert (Lo:(p4 (3+z3 q p)<=4*Z.of_N (a-2))%Z).
 { refine (returned_large q p I (paidG p) (B+olen1 (lastObj p (paidG p))) a H M ltac:(lia) _).
   rewrite Eq. unfold exitToken. lia. }
 unfold strongPrice. change (3+z3 q p) with (S (S (S (z3 q p)))) in *.
 rewrite !fourS in *. pose proof (four_pos (z3 q p)). lia.
Qed.

Theorem exit_stepT n Fb Q d ds row t c p b r :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let q:=child_size (d::ds) in let f:=3+z3 q p in
 let tok:=tokT (d::ds) (row::t) rr p in let g:=gapT (d::ds) (row::t) rr p b in
 dP d=upperP ka -> scales3 q p -> (32*p4 f<=Z.of_nat b)%Z ->
 roomAtO true n Q -> shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b r Q (zoneT (d::ds) (row::t) []) c ->
 strongPrice (S (z3 q p)) (Z.to_nat tok) /\
 exists dst, c -[tm]->* dst /\
 irrFar n Fb false f g r (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (Z.to_N tok)) []) dst /\
 g<=b /\ (Z.of_nat b-16*p4 f<=Z.of_nat g)%Z.
Proof.
 intros ka rr q f tok g E Sc High Room H (F & R & Far & Free).
 pose proof (four_pos f) as Pos.
 assert (Paid:paidG p<=b).
 { pose proof (paidG_eq p). pose proof (compare_p4 p f ltac:(unfold f,z3;lia)). lia. }
 destruct (paid_stop n Fb R Q d ds row t c p b r E Sc Paid Room H Far Free)
   as (Mid & Bound & Bs & src & (W & Z & u & Rep & Mass & ->) & Shift).
 destruct (down_any q p _ b W Z u Sc Mid ltac:(fold f;lia) Rep (freeLeftT n Fb Q) Bs r)
   as (a & Two & _ & Cost & Run).
 assert (Eq:Z.of_N a=tok).
 { rewrite Cost. unfold tok,tokT,exitToken,evenValueG,full. fold ka rr q in Mass |- *.
   cbn [clS after3] in Mass. pose proof (paidG_eq p) as U. clear - Paid Mass U. lia. }
 split;[exact (exit_price _ _ _ _ _ Sc Mid Bound Eq)|].
 assert (Tail:Fin (WOv f *> [S0]^^g *> r)) by (apply Fin_app;apply Fin_pow;exact F).
 destruct Tail as (T & Rear).
 assert (Exit:exitForm (ls (freeLeftT n Fb Q) (btoks Bs)) (N.to_nat (a-2)) (den T 0inf)
      (overflow3 (freeLeftT n Fb Q) Bs f a g r)).
 { rewrite <-Rear,N2Nat.inj_sub. apply plain_exit. lia. }
 destruct (Shift T a _ Two Run Exit) as (dst & Path & Next).
 rewrite <-Eq,N2Z.id. exists dst. split;[exact (progress_evstep _ _ _ Path)|].
 split;[exact (conj F (ex_intro _ T (conj Rear Next)))|].
 split;[exact (spend_any _ _ _ _ Sc Mid)|].
 pose proof (reserve_any _ _ _ b Sc Mid) as U. change (Z.of_nat b-8*p4 f<=Z.of_nat g)%Z in U.
 clear - Pos U. lia.
Qed.
End lin3h12_token.

Module lin3h13_start.
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e233_train lin3e242_limit lin3e213_train lin3h09_frozen lin3h09_side lin3h10_route
 lin3h07_free lin3h05_origin lin3h12_route lin3e93_sweep lin3h12_token.
Local Open Scope nat_scope.
Local Opaque roomAtO.
Theorem stepY n Fb tail Q a s g z a1 s1 g1 z1 c Price :
 let ka:=level n in
 roomAtO true n Q ->
 pricedD (upperP ka) (lineT ka Q) a s g z a1 s1 g1 z1 Price -> (s<s1 -> (32*p4 s1<=Z.of_nat g)%Z) ->
 irrFar n Fb a s g tail Q z c ->
 Price /\ exists dst, c -[tm]->* dst /\ irrFar n Fb a1 s1 g1 tail (S Q) z1 dst /\
  (s<s1 -> g1<=g /\ (Z.of_nat g-16*p4 s1<=Z.of_nat g1)%Z).
Proof.
 intros ka Room V Pay Far.
 destruct V as [death s g z w U|d ds row ss p b j E H S0a|ds ss C x v p g q D B Dr Sc].
 - destruct Far as (F & R & Side & Free).
   destruct (lin3e525_relay.free_stepO true n Fb R Q z w c Room Free U) as (dst & Run & A).
   split;[exact I|]. exists dst. split;[exact (progress_evstep _ _ _ Run)|].
   split;[exact (conj F (ex_intro _ R (conj Side A)))|]. intro L. lia.
 - assert (L:S (S p)<3+z3 j p) by (unfold z3;lia).
   destruct (exit_stepT n Fb Q d ds row ss c p b tail E S0a (Pay L) Room H Far)
     as (Paid & dst & Run & Step & Gap).
   split;[exact Paid|]. exists dst. exact (conj Run (conj Step (fun _=>Gap))).
 - assert (L:S p<finalSize q p) by (unfold finalSize;lia).
   destruct (frozen_stepT n Fb Q ds ss C x v c p g tail Room Sc (Pay L) Dr Far)
     as (Paid & dst & Run & Step & Gap).
   split;[exact Paid|]. exists dst. exact (conj Run (conj Step (fun _=>Gap))).
Qed.
Theorem scheduleY n Fb tail k Q a s g z b e h w c :
 let ka:=level n in
 (0<k -> roomAtO true n (Q+k-1)) ->
 routeActionsD (upperP ka) (fun J=>lineT ka J) Q k a s g z b e h w ->
 (38*p4 e<=Z.of_nat g)%Z ->
 irrFar n Fb a s g tail Q z c ->
 exists dst, c -[tm]->* dst /\ irrFar n Fb b e h tail (Q+k) w dst /\
  (Z.of_nat g-24*p4 e<=Z.of_nat h)%Z /\ h<=g.
Proof.
 intros ka Room A Res Far.
 refine (run_general (fun J a s g z c=>irrFar n Fb a s g tail J z c) (upperP ka) (fun J=>lineT ka J)
   (roomAtO true n) _ k Q a s g z b e h w c g A _ Res _ (le_n _) Far).
 - intros J a0 s0 g0 z0 a1 s1 g1 z1 c0 Ok [Price V] Pay Y.
   exact (proj2 (stepY n Fb tail J a0 s0 g0 z0 a1 s1 g1 z1 c0 Price Ok V Pay Y)).
 - intros i Hi. apply (earlier_roomO true n i (Q+k-1));[lia|]. apply Room. lia.
 - pose proof (four_pos s). lia.
Qed.
End lin3h13_start.

Module lin3e426_train.
Import lin3e17_val lin3e233_pass lin3e51_sweepv lin3e197_span lin3k_phi lin3b1_jump lin3b2_rle lin3d25_train lin3c3_marker lin3e116_abs.
Local Open Scope nat_scope.
Lemma tail_blank p b : mk6 *> lin3e197_span.behind (S (S p)) 0 0inf=objsV [lastObj p b] 0inf.
Proof.
 unfold lin3e197_span.behind,lastObj.
 replace (S (S p)-1) with (S p) by lia.
 rewrite dts_train by lia.
 cbn [objsV]. rewrite (dtsN_S (S p)). cbn [map trainR].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (S p)))) with (6*Lp (S p)) by lia.
 rewrite !zeros_inf. reflexivity.
Qed.
End lin3e426_train.

Module lin3e428_price.
Import lin3r_rules lin3t_round lin3b1_jump lin3b2_rle lin3r20_round lin3e107_cfold lin3e190_merge lin3e38_lvk lin3e216_room lin3e233_train
 lin3e234_fall lin3e233_pass lin3e233_end lin3e233_mark lin3e233_middle lin3e247_paid lin3e366_train lin3e235_price lin3e426_down lin3e213_train
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma last_charge q p I B a :
 let z:=z3 q p in let f:=sizeD q p in
 scales3 q p -> middle q I ->
 (Z.of_nat B<=8*p4 q+Z.of_nat (olen1 (lastObj p (paid4 p))))%Z ->
 (Z.of_N a=5+Z.of_nat B+final_val q p I (paid4 p)+lin3e190_merge.bias [] f tE)%Z ->
 (Z.of_N a<=4*p4 f)%Z.
Proof.
 intros z f Scale Mid Bound Eq.
 destruct (train3_range _ _ _ Scale Mid) as (_ & Low & High).
 assert (Q:5<=q /\ S (S p)<=q /\ q<=z) by (unfold z,z3;destruct Scale;lia).
 pose proof (compare_p4 q z ltac:(lia)).
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as Hlin. rewrite <-p4_eq in Hlin.
 pose proof (mass_formula (S (S p))).
 change (Z.of_nat B<=8*p4 q+Z.of_nat (trainMass (S (S p))+(15+N.to_nat (N.of_nat (paid4 p)))))%Z in Bound.
 assert (A:(p4 f=64*p4 z)%Z) by (change (p4 (S (S (S z)))=64*p4 z)%Z;rewrite !fourS;lia).
 assert (G:(lin3e190_merge.bias [] f tE= -4*Z.of_nat f-8)%Z).
 { unfold lin3e190_merge.bias,normal. cbn [baseF tlen tc length]. lia. }
 unfold final_val in Eq. fold z in Low,High,Eq. rewrite G in Eq. lia.
Qed.
Theorem bounded_after q p I W Z v l :
 let f:=sizeD q p in
 scales3 q p -> middle q I -> Rep (after3 q p I (paid4 p)) W Z ->
 (Z.of_nat (full KE [] W v (N.to_nat Z))<=8*p4 q+Z.of_nat (olen1 (lastObj p (paid4 p))))%Z ->
 exists a, (2<=a)%N /\ (p4 f<=4*Z.of_N (a-2))%Z /\
 (Z.of_N a<=4*p4 f)%Z /\
 cfgS (after3 q p I (paid4 p)) W l v ([S0]^^(N.to_nat Z) *> 0inf)
 -[tm]->+ bare f l a.
Proof.
 intros f A M R Bound.
 set (b:=Z.to_nat (16*p4 f)).
 assert (H:(16*p4 f<=Z.of_nat b)%Z) by (unfold b;pose proof (four_pos f);lia).
 set (V:=final_val q p I b). set (g:=N.to_nat Z+(b-paid4 p)).
 set (B:=full KE [] W v g).
 destruct (lin3h09_down.room_any q p I b W Z v A M H R:data KE [] f V B W v g /\ (8*p4 f<=lin3e213_contact.base f-V-Z.of_nat (lin3m2_ahalf.cOv f))%Z) as (D & J).
 destruct (discard KE [] f V B W v g l 0inf ltac:(discriminate) D)
  as (s & m & h & _ & K & Y & U & Run).
 pose proof (four_pos f).
 destruct (even_fall f s m h V B K Y U ltac:(lia)) as (X & L & T).
 eexists. split;[exact L|]. split.
 - refine (returned_large q p I b B _ A M _ X).
   pose proof (paid4_eq p). unfold B,full,g. lia.
 - split.
   { refine (last_charge q p I _ _ A M Bound _). unfold B,full,g,V,final_val in X.
     unfold full,final_val. pose proof (paid4_eq p). assert (p4 p<=p4 f)%Z by (apply compare_p4;unfold f,sizeD,z3;lia).
     fold f b in X |- *. lia. }
   specialize (T l [] 0inf). unfold overflow3 in T. rewrite zeros_inf in T.
   unfold packet in Run. rewrite zeros_inf in Run |- *.
   exact (evstep_progress_trans _ _ _ _ Run T).
Qed.
End lin3e428_price.

Module lin3e428_train.
Import lin3e233_mark lin3e233_end lin3e233_pass lin3e233_middle lin3e197_span lin3r_rules lin3c3_marker lin3e107_cfold lin3e190_merge lin3e426_down
 lin3e247_paid lin3e366_train lin3e426_train lin3e428_price lin3e233_word lin3e213_contact lin3e93_sweep.
Local Open Scope nat_scope.
Theorem bounded_train q p I B l c :
 scales3 q p -> lin3e233_middle.middle q I -> (Z.of_nat B<=8*p4 q)%Z ->
 holding (firstOdd q I) B l (mk6 *> lin3e197_span.behind (S (S p)) 0 0inf) c ->
 exists a, (2<=a)%N /\ (p4 (sizeD q p)<=4*Z.of_N (a-2))%Z /\
 (Z.of_N a<=4*p4 (sizeD q p))%Z /\ c -[tm]->+ bare (sizeD q p) l a.
Proof.
 intros A M Bound Start.
 assert (Paid:(p4 p<=Z.of_nat (paid4 p))%Z) by (rewrite paid4_eq;lia).
 rewrite (tail_blank p (paid4 p)) in Start.
 pose proof (lin3f79_base.vobjXC_ok _ _ _ (end3 q p I (paid4 p) A M Paid)) as Step.
 destruct (pass_word _ _ _ _ _ l 0inf c Step Start)
   as (mid & Run & W & Z & u & Y & T & ->).
 assert (Cost:(Z.of_nat (full KE [] W u (N.to_nat Z))<=8*p4 q+Z.of_nat (olen1 (lastObj p (paid4 p))))%Z).
 { cbn [clS lin3e233_end.after3] in T.
   unfold full. rewrite T,Nat2Z.inj_add. apply Z.add_le_mono_r. exact Bound. }
 destruct (bounded_after q p I W Z u l A M Y Cost) as (a & L & Price & Max & Path).
 exists a. exact (conj L (conj Price (conj Max (evstep_progress_trans _ _ _ _ Run Path)))).
Qed.
End lin3e428_train.

Module lin3e626_direct.
Import lin3e526_stop lin3e526_join lin3e582_cap lin3e621_exit lin3r_rules lin3b2_rle lin3e20_asc lin3e25_body lin3e279_rows lin3e292_room lin3e233_mark
 lin3e233_train lin3e366_train lin3e626_kind lin3e626_leaf lin3e77_real lin3e93_sweep lin3e213_train lin3e233_middle lin3e233_word lin3e213_contact
 lin3e292_return lin3e292_price lin3e292_choose lin3e428_train lin3e624_price lin3e624_run lin3e624_vpaid lin3e625_walk lin3e626_limit lin3e625_shift
 lin3e221_loop lin3e223_place lin3e41_tow lin3e281_clear lin3h05_origin.
Local Open Scope nat_scope.
Definition directGuard s p q :=
 match s with
 | Swept _ => False
 | DeathTrain => scales3 q p
 | _ => separation q p
 end.
Lemma train_band q p v :
 (p4 (sizeD q p)<=4*Z.of_N (v-2))%Z -> (Z.of_N v<=4*p4 (sizeD q p))%Z ->
 payBand p q (N.to_nat (v-2)).
Proof.
 replace (sizeD q p) with (S (S (S (S (S (p+q)))))) by (unfold sizeD,z3;lia).
 rewrite !fourS. pose proof (four_pos (p+q)). unfold payBand. lia.
Qed.
Local Opaque child_size p4.
Section Far. Context {ic:lin3e476_step.Far}.
(* Each suffix sees only the register and its mass. The number actually
   paid and the shape of the exit suffice for all the earlier rows. *)
Lemma direct_leaf s p q I B l c :
 let rho:=bres I in
 directGuard s p q -> lin3e233_middle.middle q I -> (Z.of_nat B<=8*p4 q)%Z ->
 holding (firstOdd q I) B l (suffix s p) c ->
 paidEnd c l p q (suffix (nextKind s rho) (nextSize s p q rho)).
Proof.
 intros rho A M L Start. destruct s;[contradiction| | |].
 - destruct (bounded_train q p I B l c A M L Start) as (a & Min & Low & High & Run).
   rewrite <-train_transition.
   exact (pay_bare _ _ _ _ _ _ Min (train_band _ _ _ Low High) Run).
 - destruct Start as (W & G & n & RepW & Mass & ->).
   destruct (direct_return q p I W G l n A M RepW) as (a & Min & Eq & Run).
   rewrite Mass in Eq. rewrite WOv_fzB in Run by lia.
   rewrite <-B_transition. refine (pay_back _ _ _ _ _ _ _ Min _ Run).
   pose proof (back_large (parity I) q p I B A M).
   pose proof (B_cap (parity I) q p I B A M L). unfold payBand. lia.
 - destruct Start as (W & G & n & RepW & Mass & ->).
   destruct (v_sweep q p I W G l n A M RepW) as (dst & Run & Out).
   rewrite Mass in Out. set (o:=parity I) in *. set (y:=heightAt o q p) in *.
   set (J:=B+vSize o p-10) in *.
   pose proof (v_large o q p I J A M) as Low. fold y in Low.
   pose proof (four_pos y) as Pos.
   rewrite <-V_transition. split;[apply v_finite|].
   exists (Z.to_nat (vAmount o y (vBill o q p I) J)),dst. split.
   + pose proof (V_cap o q p I B A M L) as High. fold y J in High.
     pose proof (proj1 (proj2 (size_cost o q p I B A M L))) as H. fold y in H.
     unfold payBand. lia.
   + exact (conj Run (v_form o y (vBill o q p I) J _ _ ltac:(lia) Out)).
Qed.
(* The suffix consumes only the register. A proof of its payment, for
   an arbitrary left side, lifts to every row of either profile. *)
Theorem read_exit o n Fb Q d ds row ss Rt c (Band:nat->Prop) rear :
 let k:=level n in let r:=atDateO o k Q in let q:=child_size (d::ds) in
 let I:=leafReading (d::ds) (row::ss) r in let B:=leafMass (d::ds) (row::ss) r in
 roomAtO o n Q -> dP d=upperP k -> shortPath d ds row ss r ->
 freeAtO o n Fb Rt Q (zoneT (d::ds) (row::ss) []) c ->
 (forall l src, lin3e233_middle.middle q I -> (Z.of_nat B<=8*p4 q)%Z ->
    holding (firstOdd q I) B l (den Rt 0inf) src ->
    Fin rear /\ exists v dst, Band v /\ src -[tm]->+ dst /\ exitForm l v rear dst) ->
 exists R v dst, rear=den R 0inf /\ Band v /\ c -[tm]->+ dst /\
 freeAtO o n Fb R (S Q) (zoneT (d::ds) (cleared (d::ds) (row::ss) r (N.of_nat (v+2))) []) dst.
Proof.
 intros k r q I B Room E Short Free Pay.
 pose proof (mass_short k 1 _ _ _ _ _ ltac:(unfold k,level;lia) E Short) as Cap.
 destruct (path_stopO o n Fb Rt Q d ds row ss c E Short Free)
   as (src & Walk & u & x & Carry & Bs & Ge & (Mid & Hold) & Gap).
 destruct (Pay _ _ Mid Cap Hold) as ((R & Tail) & v & out & Paid & Run & Exit).
 rewrite Tail in Exit.
 destruct (shift_exit o n Fb Q u x Bs v R _ out Room Carry Ge Exit (Gap v R (upperP k)))
   as (dst & Move & End).
 exists R,v,dst. split;[exact Tail|]. split;[exact Paid|]. split;[|exact End].
 exact (progress_trans _ _ _ _ Walk (progress_trans _ _ _ _ Run Move)).
Qed.
End Far.
End lin3e626_direct.

Module lin3h67_far.
Import Znumtheory Zpow_facts lin3h12_route.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Lemma still_actions P f k : forall u a s g z w (b:bool) (p:nat),
 routeActionsD P f u k a s g z a s g w -> lin3e583_pass.routeActions P f u k b p z b p w.
Proof.
 induction k as [|k IH];intros u a s g z w b p T.
 - destruct T as (_ & _ & _ & ->). repeat split.
 - destruct T as (a1 & s1 & g1 & z1 & St & T).
   pose proof (lin3h12_route.actions_orderD _ _ _ _ _ _ _ _ _ _ _ _ T) as O1.
   destruct (lin3h12_route.route_orderD _ _ _ _ _ _ _ _ _ _ St)
     as [(E & Eg & Ea & U)|(L & _)];[|exfalso;lia]. subst a1 s1 g1.
   exists b,p,z1. split;[exact (lin3e582_flow.ascendAt _ _ b p z z1 U)|exact (IH _ _ _ _ _ _ b p T)].
Qed.
End lin3h67_far.

Module lin3e740_finish.
Import Individual62 lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e626_kind lin3e740_end.
Lemma tail_items p P : suffix DeathTrain p=itemsV (finalItems P p) 0inf.
Proof. exact (lin3e426_train.tail_blank p (finishPay P)). Qed.
End lin3e740_finish.

Module lin3e630_seed.
Import Individual62 lin3e570_slots lin3e41_tow lin3e525_tick lin3e570_row lin3e20_zone lin3e42_fast lin3e570_lift lin3e582_flow lin3e583_pass
 lin3e630_band lin3e583_lift lin3e626_kind lin3e572_start lin3e572_nine lin3e572_short lin3e536_flow lin3e536_block lin3e306_gap lin3e582_route
 lin3e213_train.
Local Open Scope nat_scope.
Local Opaque rowIn rowPrice feeAt sentAt keptAt.
Definition fourFund d r h :=
 (forall i,h<=i<h+4 -> rowFund d r i) /\
 route (dP d) (rowPrice d r (h+3)) (feeAt d r h).
Lemma payment_gate d r h v p :
 let P:=dP d in let q:=S (Pnx P) in
 RegA P -> 20<=p -> p+6<=q -> payBand p q v -> fourFund d r h ->
 routeGate d r h (N.of_nat v) /\ narrowSeed (Pnx P) (sentAt d r h (N.of_nat v)).
Proof.
 intros P q R L U B [F T].
 destruct (price_cap d r h (F h ltac:(lia))) as [A J].
 destruct (price_cap d r (S h) (F (S h) ltac:(lia))) as [C D].
 destruct (direct_seed P p v _ _ _ _ R L U B A J C D (proj1 T) (proj1 (proj2 T))) as [G N].
 split;[|exact N]. split;[exact F|]. split;[exact T|].
 unfold savedAt in *. pose proof (four_pos q). unfold q,P in *. lia.
Qed.
Theorem paid_block d r h v p z :
 let P:=dP d in let C:=Pnx P in let q:=S C in let u:=sentAt d r h (N.of_nat v) in
 RegA P -> RegA C -> 20<=p -> p+6<=q -> payBand p q v -> fourFund d r h ->
 h mod 2=1 -> emptySlots d r h (N.of_nat v) z [] ->
 exists w, routeActions P (rowIn d r) h 4 false 0 z false 0 w /\
 emptySlots d r (h+4) (keptAt d r h) w (singleton C u) /\
 narrowSeed C u /\ short_gap C u /\ (forall x t, ~Rise C x (singleton C u) t).
Proof.
 intros P C q u R RC L U B F H E.
 destruct (payment_gate d r h v p R L U B F) as [G N].
 destruct (route_four d r h _ z false 0 [] false 0 _ R H G E
   (include_action _ _ _ _ _ _ _ _ (new_single P 0 u R N))) as (w & M & D).
 exists w. split;[exact M|]. split;[exact D|]. split;[exact N|]. split.
 - change (narrowSeed C u) in N. unfold short_gap,narrowSeed in *. lia.
 - intros x t. exact (no_upper_merge C u x t RC N).
Qed.
End lin3e630_seed.

Module lin3e638_slots.
Import lin3e20_zone lin3e41_tow lin3e570_row lin3e558_quiet lin3e619_place lin3e619_short lin3e544_head lin3e530_ledger lin3e551_read lin3e569_track.
Local Open Scope nat_scope.
Lemma armed_present d r u z :
 let g:=rowIn d r in let P:=dP d in
 armed d u (g 0) (g 1) (g 2) z ->
 present d r 2 (readyPair P (g 0) (g 1) u).
Proof.
 intros g P (_ & Seed & A & B & S0 & _).
 split.
 - split.
   + unfold readyPair. eexists. eexists. eexists. eexists. exists (@nil lev).
     split;[reflexivity|]. split;[exact (proj1 (budget_solid _ _ _ (proj1 S0)))|].
     split;[|split;[exact (le_S _ _ (le_n _))|exact (le_n _ )]].
     change ([g 1]=[tagged (dlam d) (dkap d) r 2 0]).
     rewrite (first_tagged _ _ _ (proj1 (proj2 (proj1 B))) 1). reflexivity.
   + unfold readyPair,exactCount. rewrite visible_row. reflexivity.
 - unfold readyPair. apply read_stock.
   exact (conj eq_refl (proj2 (arm_pair _ _ _ _ Seed A B))).
Qed.
End lin3e638_slots.

Module lin3e636_ports.
Import Individual62 lin3b2_rle lin3r_rules lin3e20_zone lin3e583_pass.
Local Open Scope nat_scope.
Definition visitState := list run -> nat -> list lev -> state * (side * sym * Stream sym) -> Prop.
Definition flatVisits P g m (A:visitState) :=
 forall R j t c q a p w, j+q<=m -> 0<q -> A R j t c ->
 routeActions P g j q a p t a p w ->
 exists dst,c -[tm]->+ dst /\ A R (j+q) w dst.
End lin3e636_ports.

Module lin3e640_stop.
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e570_slots lin3e630_seed lin3e572_start lin3e536_flow lin3e306_gap lin3e525_tick lin3e551_read
 lin3e257_forget.
Local Open Scope nat_scope.
Local Opaque fourFund sentAt.
Definition atTen d r h v z :=
 let C:=Pnx (dP d) in let u:=sentAt d r h (N.of_nat v) in
 present d r 10 z /\ phaseR (visible z)=6-h /\ List.tl z=singleton C u /\
 narrowSeed C u /\ short_gap C u /\ (forall x t, ~Rise C x (singleton C u) t).
Definition lastPrices d r h :=
 fourFund d r h /\ forall i,h+4<=i<10 -> rowFund d r i.
End lin3e640_stop.

Module lin3e689_arm.
Import lin3e41_tow lin3e93_sweep lin3e619_guard lin3e619_short lin3e570_row lin3e582_route lin3e622_scan lin3e261_birth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque rowPrice.
Theorem first_arm d r u :
 let g:=rowIn d r in
 lin3e42_fast.RegA (dP d) -> (0<=lin3e573_order.capital d r)%Z -> seedRoom d u ->
 (forall h,h<3 -> rowFund d r h) ->
 ((0<=initialHit d r)%Z -> lin3e581_paid.accepts (dP d) (initialHit d r)) ->
 armed d u (g 0) (g 1) (g 2) (rowPrice d r 2) /\ (4*initialHit d r<=p4 (2*S (dP d)+2))%Z.
Proof.
 intros g R Cap Seed F Acc.
 pose proof (first_hit d r R Cap F) as Hit.
 split;[|exact (proj2 Hit)].
 destruct (scan_second d r F) as (A & B & Scan & Z0).
 refine (conj R (conj Seed (conj A (conj B (conj Scan (conj Z0 _)))))).
 apply (proj1 (pair_route d _ _ _ R A B)). apply accepted_route.
 - rewrite (pair_hit d _ _ _ R A B). exact Hit.
 - rewrite (pair_hit d _ _ _ R A B). exact (Acc (proj1 Hit)).
Qed.
End lin3e689_arm.

Module lin3e617_path.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_row lin3e570_ready lin3e570_chain lin3e583_pass lin3e583_block lin3e583_chain.
Local Open Scope nat_scope.
Definition chain := list (ldat*Z).
Fixpoint clockAt (ds:chain) j :=
 match ds with []=>j | _::xs=>thirdDate (clockAt xs j) end.
Fixpoint ticks (ds:chain) (q:nat) :=
 match ds with []=>q | _::xs=>4*ticks xs q end.
Fixpoint due (ds:chain) j : Prop :=
 match ds with
 | []=>True
 | (d,r)::xs=> (forall i,i<=clockAt xs j -> routePaid d r i) /\ due xs j
 end.
Inductive callers : chain -> nat -> (nat->Z) -> list lev ->
                    nat -> (nat->Z) -> nat -> list lev -> Prop :=
| noCaller P f j t : callers [] P f t P f j t
| oneCaller d r xs z w C g j t :
 RegA (dP d) -> overRow d r (clockAt xs j) z w ->
 callers xs (Pnx (dP d)) (childClock d r) w C g j t ->
 callers ((d,r)::xs) (dP d) (rowIn d r) z C g j t.
Lemma clock_ticks ds j q : clockAt ds (j+q)=clockAt ds j+ticks ds q.
Proof.
 induction ds as [|a s IH];[reflexivity|].
 cbn [clockAt ticks]. rewrite IH. unfold thirdDate. lia.
Qed.
Theorem calls_continue ds P f z C g j t :
 callers ds P f z C g j t -> forall q a p b e v,
 due ds (j+q) -> routeActions C g j q a p t b e v ->
 exists w,routeActions P f (clockAt ds j) (ticks ds q) a p z b e w /\
     callers ds P f w C g (j+q) v.
Proof.
 intro A. induction A as [P f j t|d r xs z w C g j t R O X IH];intros q a p b e v D U.
 - exists v. split;[exact U|constructor].
 - destruct D as [L B]. rewrite clock_ticks in L.
   destruct (IH q a p b e v B U) as (w1 & T & Y).
   destruct (route_chain _ _ _ _ _ _ _ _ _ _ _ R L O T) as (s & Run & End).
   exists s. split;[exact Run|]. apply (oneCaller d r xs s w1 _ _ _ _ R);[rewrite clock_ticks;exact End|exact Y].
Qed.
End lin3e617_path.

Module lin3e617_lift.
Import Individual62 lin3r_rules lin3e595_calls lin3e514_deficit lin3e549_bounds lin3e550_first lin3e555_age lin3e578_head lin3e583_pass lin3e221_loop
 lin3e525_bridge lin3e525_depth lin3e614_run lin3e617_path.
Local Open Scope nat_scope.
Local Opaque firstPrice rootCall freeAt ageBase lin3e223_place.upperP lin3e540_touch.atDate.
Lemma tick_scale ds q : ticks ds q=4^length ds*q.
Proof.
 induction ds as [|a s IH];[cbn [ticks length Nat.pow];lia|].
 cbn [ticks length Nat.pow]. rewrite IH. lia.
Qed.
Definition pending n Fb R ds C g j t c :=
 let k:=level n in
 exists s,rootCall k (clockAt ds j) s /\
 callers ds (upstairs k) (ageBase k) (List.tl s) C g j t /\
 freeAt n Fb R (callDate (clockAt ds j)) s c.
Theorem advance_calls n Fb R ds C g j t c x q w :
 let k:=level n in
 4<=k -> lin3e595_calls.callsOK k x -> clockAt ds (j+q)<=x -> 0<q ->
 pending n Fb R ds C g j t c -> due ds (j+q) ->
 routeActions C g j q false 0 t false 0 w ->
 exists dst,c -[tm]->+ dst /\ pending n Fb R ds C g (j+q) w dst.
Proof.
 intros k K X L Q (s & B & T & H) D V.
 destruct (calls_continue _ _ _ _ _ _ _ _ T _ _ _ _ _ _ D V) as (a & Path & Y).
 rewrite clock_ticks in L.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X L B Path) as (z & Run & Call & E).
 pose proof (lin3e595_calls.calls_room n x (callDate (clockAt ds j+ticks ds q)) X ltac:(unfold callDate;lia)) as Room.
 assert (Non:0<ticks ds q) by (rewrite tick_scale;apply Nat.mul_pos_pos;[pose proof (Nat.pow_nonzero 4 (length ds) ltac:(lia));lia|lia]).
 remember (4*ticks ds q) as steps eqn:Eq in Run. destruct steps;[lia|].
 assert (J:callDate (clockAt ds j)+S steps=callDate (clockAt ds j+ticks ds q))
    by (unfold callDate;lia).
 destruct (run_flat n Fb R (callDate (clockAt ds j)) steps false 0 s false z c
   (earlier_room n (callDate (clockAt ds j)+S steps) (callDate (clockAt ds j+ticks ds q)) ltac:(rewrite J;lia) Room) Run H) as (dst & P & F).
 exists dst. split;[exact P|]. exists z. rewrite clock_ticks,E. rewrite J in F.
 exact (conj Call (conj Y F)).
Qed.
End lin3e617_lift.

Module lin3e636_base.
Import lin3e91_chain lin3e617_lift lin3e636_ports.
Local Open Scope nat_scope.
Definition clockState n D P g : visitState :=
 fun R j t c => lin3e617_lift.pending n (Fb1R (S n)) R D P g j t c.
End lin3e636_base.

Module lin3e619_join.
Import Individual62 lin3e617_path.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e230_cost.thirdGap.
Lemma earlier_clock ds i j : i<=j -> clockAt ds i<=clockAt ds j.
Proof.
 intro A. replace j with (i+(j-i)) by lia. rewrite clock_ticks. lia.
Qed.
Lemma paid_prefix ds i j : i<=j -> due ds j -> due ds i.
Proof.
 intro A. induction ds as [|[d r] ds IH];[trivial|].
 intros [B V]. split;[|exact (IH V)]. intros x H.
 exact (B x (Nat.le_trans _ _ _ H (earlier_clock ds _ _ A))).
Qed.
End lin3e619_join.

Module lin3e619_request.
(* The clock advances by four times as many steps at the parent.
   All but the last step are ordinary actions. The last one carries
   the observation made at the child back through the caller. *)
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_row lin3e570_ready lin3e570_chain lin3e582_flow lin3e583_pass lin3e583_block
 lin3e583_chain lin3e617_path.
Local Open Scope nat_scope.
Definition through_row a p (Test:chain->nat->(nat->Z)->nat->list lev->Prop) :=
 forall d r xs h z t, RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 overRow d r h z t ->
 Test xs (Pnx (dP d)) (childClock d r) h t ->
 exists s,routeActions (dP d) (rowIn d r) (thirdDate h) 3 a p z a p s /\
   Test ((d,r)::xs) (dP d) (rowIn d r) (thirdDate h+3) s.

Theorem climb a p Test ds P f z C g j t :
 through_row a p Test -> callers ds P f z C g j t -> due ds (S j) -> Test [] C g j t ->
 exists q s,S (clockAt ds j+q)=clockAt ds (S j) /\
 routeActions P f (clockAt ds j) q a p z a p s /\
 Test ds P f (clockAt ds j+q) s.
Proof.
 intros Up A. induction A as [P f j t|d r xs z w C g j t R O X IH];intros D T.
 - exists 0,t. cbn [clockAt]. rewrite Nat.add_0_r. split;[reflexivity|]. split;[repeat split|exact T].
 - destruct D as [L B]. destruct (IH B T) as (q & s & E & Run & Step).
   rewrite <-E in L.
   destruct (route_chain d r (clockAt xs j) q z w a p a p s R
     (fun i I=>L i (le_S _ _ I)) O Run) as (v & First & Slots).
   destruct (Up _ _ _ _ _ _ R L Slots Step) as (b & V & W).
   exists (4*q+3),b. cbn [clockAt].
   split;[rewrite <-E;unfold thirdDate;lia|]. split.
   + refine (route_join _ _ _ (4*q) 3 _ _ _ _ _ _ _ _ _ First _).
     replace (thirdDate (clockAt xs j)+4*q) with (thirdDate (clockAt xs j+q)) by (unfold thirdDate;lia). exact V.
   + replace (thirdDate (clockAt xs j)+(4*q+3)) with (thirdDate (clockAt xs j+q)+3)
       by (unfold thirdDate;lia). exact W.
Qed.

(* A request, a marker or a walk leaves a new stack of callers at the
   next tick. The same ascent transports each of these three actions. *)
Definition returns (Step:nat->Z->list lev->list lev->Prop) C g j v ds P (f:nat->Z) h s :=
 S h=clockAt ds (S j) /\
 exists w,Step P (f h) s w /\ callers ds P f w C g (S j) v.

Lemma return_step a p (Step:nat->Z->list lev->list lev->Prop) C g j v :
 (forall d r h z t y, RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
    overRow d r h z t -> Step (Pnx (dP d)) (childClock d r h) t y ->
    exists b c,routeActions (dP d) (rowIn d r) (thirdDate h) 3 a p z a p b /\
      Step (dP d) (rowIn d r (thirdDate h+3)) b c /\ overRow d r (S h) c y) ->
 through_row a p (returns Step C g j v).
Proof.
 intros Parent d r xs h z t R L O (E & y & Act & Y).
 destruct (Parent d r h z t y R L O Act) as (b & c & V & W & T).
 exists b. split;[exact V|]. split;[cbn [clockAt];rewrite <-E;unfold thirdDate;lia|].
 exists c. split;[exact W|]. apply (oneCaller _ _ _ _ y _ _ _ _ R);[rewrite <-E;exact T|exact Y].
Qed.
End lin3e619_request.

Module lin3e619_top.
Import Individual62 lin3e582_flow lin3e583_pass lin3e617_path lin3e617_lift lin3e595_calls lin3e614_run lin3e525_relay lin3e540_touch lin3e578_head
 lin3e549_bounds lin3e221_loop lin3e514_deficit lin3e223_place lin3e550_first lin3e555_age lin3r_rules lin3e619_request lin3e525_bridge.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e230_cost.thirdGap firstPrice rootCall upperP atDate ageBase freeAt.
Definition waitingAt n Fb R ds C g j t p e v dst :=
 let k:=level n in let Q:=callDate (clockAt ds (S j)-1) in
 exists s w,freeAt n Fb R Q s dst /\ rootCall k (clockAt ds (S j)-1) s /\
    routeAt (upperP k) (atDate k Q) true p s false e w /\
    callers ds (upstairs k) (ageBase k) (List.tl w) C g (S j) v /\ (ds=[] -> List.tl s=t).
Lemma run_prefix n Fb R Q q a p z s c :
 roomAt n (Q+q) ->
 routeActions (upperP (level n)) (atDate (level n)) Q q a p z a p s ->
 freeAt n Fb R Q z c ->
 exists dst,c -[tm]->* dst /\ freeAt n Fb R (Q+q) s dst.
Proof.
 intros B T H. destruct q as [|q].
 - destruct T as (_ & _ & ->). rewrite Nat.add_0_r. exists c. exact (conj (evstep_refl _ _) H).
 - destruct (run_flat _ _ _ _ _ _ _ _ _ _ _ B T H) as (dst & P & F).
   exists dst. exact (conj (progress_evstep _ _ _ P) F).
Qed.
Theorem at_root a p Test n Fb R ds C g j t c x :
 let k:=level n in let h:=clockAt ds (S j)-1 in
 4<=k -> callsOK k x -> clockAt ds (S j)<=x ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (S j) ->
 through_row a p Test -> Test [] C g j t ->
 exists dst z,c -[tm]->* dst /\ freeAt n Fb R (callDate h) z dst /\
 rootCall k h z /\ Test ds (upstairs k) (ageBase k) h (List.tl z) /\
 (ds=[] -> List.tl z=t).
Proof.
 intros k h K X L (s & B & T & H) D Up U.
 destruct (climb a p Test _ _ _ _ _ _ _ _ Up T D U) as (q & w & A & Path & Step).
 assert (E:clockAt ds j+q=h) by (unfold h;lia).
 assert (F:clockAt ds j+q<=x) by lia.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X F B Path) as (z & Run & Call & Z).
 rewrite E in Call,Step. rewrite <-Z in Step.
 pose proof (lin3e595_calls.calls_room n x (callDate h) X ltac:(unfold callDate;lia)) as Room.
 assert (W:callDate (clockAt ds j)+4*q=callDate h) by (unfold callDate;lia).
 destruct (run_prefix n Fb R (callDate (clockAt ds j)) (4*q) a p s z c
    ltac:(rewrite W;exact Room) Run H) as (dst & P & S0).
 rewrite W in S0. exists dst,z. refine (conj P (conj S0 (conj Call (conj Step _)))).
 intro Ds. subst ds. cbn [clockAt] in A. assert (q=0) by lia. subst q.
 destruct Path as (_ & _ & P0). rewrite Z,<-P0. inversion T. reflexivity.
Qed.

Theorem expose_request n Fb R ds C g j t c x p e v :
 let k:=level n in
 4<=k -> lin3e595_calls.callsOK k x -> clockAt ds (S j)<=x ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (S j) ->
 routeAt C (g j) true p t false e v ->
 exists dst,c -[tm]->* dst /\ waitingAt n Fb R ds C g j t p e v dst.
Proof.
 intros k K X L H D U.
 set (Step:=fun P r z w=>routeAt P r true p z false e w).
 assert (Up:through_row true p (returns Step C g j v)).
 { apply return_step. intros d r h z t' y Rg Pay O V.
   destruct (lin3e583_chain.upper_receipt d r h z p t' e y Rg Pay O V) as (b & w & A & W & _ & T).
   exists b,w. exact (conj A (conj W T)). }
 destruct (at_root _ _ _ _ _ _ _ _ _ _ _ _ _ K X L H D Up
   (conj eq_refl (ex_intro _ v (conj U (noCaller C g (S j) v)))))
   as (dst & z & Run & S0 & Call & (_ & w & Step0 & Y) & Empty).
 pose proof (regular_limit k x (callDate (clockAt ds (S j)-1)) K X ltac:(unfold callDate;lia)) as J.
 destruct (regular_accept _ _ _ _ _ _ _ _ K Call J Step0) as (b & V & _ & Z0 & _).
 exists dst. split;[exact Run|]. exists z,b. rewrite Z0. exact (conj S0 (conj Call (conj V (conj Y Empty)))).
Qed.
End lin3e619_top.

Module lin3e615_cross.
Import Individual62 lin3r_rules lin3e476_step lin3e41_tow lin3e233_mark lin3e366_train lin3e233_train lin3e526_stop lin3e279_rows lin3e529_join lin3e582_flow.
Local Open Scope nat_scope.
Local Opaque zoneT.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma open_plan P r p z e w :
 routeAt P r true p z false e w ->
 exists d ds row ss,
 dP d=P /\ shortPath d ds row ss r /\ scales3 (child_size (d::ds)) (p-2) /\
 z=zoneT (d::ds) (row::ss) [] /\ e=sizeD (child_size (d::ds)) (p-2) /\
 w=newRows (d::ds) (row::ss) r p.
Proof.
 intro V. inversion V;subst.
 exists d,ds,row,ss. exact (conj eq_refl (conj H0 (conj H1 (conj eq_refl (conj eq_refl eq_refl))))).
Qed.
Local Opaque newRows.
Lemma drop_height a b : sizeD a b-3=z3 a b.
Proof. unfold sizeD. lia. Qed.
End Far.
End lin3e615_cross.

Module lin3e629_hit.
Import lin3e279_rows lin3e540_touch lin3e549_bounds lin3e526_stop lin3e617_path lin3r_rules lin3e223_place lin3e626_leaf lin3e20_zone lin3e41_tow
 lin3e521_scale lin3e233_train lin3e366_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque child_size atDate.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma same_child C ds h :
 dvHeight C h=sizeD (child_size ds) (dbHeight C h-2) ->
 child_size ds=S (Pnx C).
Proof. unfold dvHeight,sizeD,z3. lia. Qed.
(* Without callers the contacted path starts with precisely the pending rows. *)
Definition digitAt k (D:chain) j t rho := D=[] ->
 let r:=atDate k (callDate j) in
 exists d ds row ss,dP d=upperP k /\ shortPath d ds row ss r /\
 List.tl (zoneT (d::ds) (row::ss) [])=t /\ rho=bres (leafReading (d::ds) (row::ss) r).
End Far.
End lin3e629_hit.

Module lin3e625_root.
Import Individual62 lin3e595_calls lin3e34_tr lin3e551_gap lin3e551_stamp lin3e558_pass lin3e525_tick lin3e544_write lin3e578_head lin3e614_lift lin3e578_gap
 lin3e223_place lin3e540_touch lin3e544_head lin3e546_gate lin3e549_bounds lin3e615_edit lin3e617_path lin3e615_parent.
Local Open Scope nat_scope.
Lemma call_rest ka u rs G g gf t w :
 4<=ka -> rootCall ka u (lvOf (upperP ka) (rs,G,Some g,Some gf)::t) ->
 rootLimit ka (callDate u) ->
 resumeAt ka (S u)
   (lvOf (upperP ka) (afterCarry (upperP ka) (atDate ka (callDate u)) rs g)::w).
Proof.
 intros K T L. pose proof (proj1 T) as R.
 destruct (call_terms _ _ _ _ _ _ _ K T L) as (g' & gf' & i & h & k & A & B & _ & _ & Scan & Pay & _).
 injection A as <-. injection B as <-.
 split.
 - replace (launch (S u)) with (S (callDate u)) by (unfold callDate,launch;lia).
   exact (write_drop ka (callDate u) rs _ g (Some gf) t _ 0%N w K R (proj2 (budget_solid _ _ _ (proj1 Scan)))).
 - split;[exact (carry_stock _ _ _ _ _ w Pay)|].
   apply (gap_call ka u _ _ K T). exact (sent_full _ _ _ _ _ _ _ _ K R (proj1 (proj2 (proj1 Pay)))).
Qed.
Lemma paid_callers ds P f z C g j w v :
 callers ds P f z C g j w -> w<>[] ->
 z<>[] /\ callers ds P f (paidRows v z) C g j (paidRows v w).
Proof.
 intro H. induction H as [|d r xs z t C g j w D A B IH];intro N.
 - split;[exact N|constructor].
 - destruct (IH N) as [V E]. split.
   + destruct A as ((((rs & G & a & b & s & -> & _) & _) & _) & _). discriminate.
   + exact (oneCaller _ _ _ _ _ _ _ _ _ D (paid_parent _ _ _ _ _ _ A V) E).
Qed.
End lin3e625_root.

Module lin3e625_resume.
Import Individual62 lin3e578_head lin3e614_lift lin3e223_place lin3e540_touch lin3e546_gate lin3e549_bounds lin3e582_flow lin3e41_tow lin3e529_join
 lin3e526_stop lin3e261_pay lin3e281_clear lin3e280_gap lin3e257_budget lin3e625_root.
Local Open Scope nat_scope.
Local Opaque upperP atDate resumeAt rootCall.
Lemma carried_head k u d ds row ss p :
 let Q:=callDate u in let r:=atDate k Q in
 let z:=zoneT (d::ds) (row::ss) [] in let w:=newRows (d::ds) (row::ss) r p in
 4<=k -> rootLimit k Q -> rootCall k u z -> dP d=upperP k ->
 shortPath d ds row ss r -> List.tl w<>[] ->
 resumeAt k (S u) w.
Proof.
 intros Q r z w K B H E A N. destruct row as [[[rs G] [g|]] [gf|]];try (destruct ds;contradiction).
 destruct ds as [|e ds];[exfalso;apply N;reflexivity|].
 destruct A as [((M & F & J) & _) _].
 unfold w,newRows. cbn [zoneT cleared]. unfold empty_row at 1.
 unfold coin at 1. cbn [payment brief]. rewrite <-J.
 unfold z in H. cbn [zoneT] in H. rewrite E in H |- *.
 exact (call_rest k u rs G g gf _ _ K H B).
Qed.
End lin3e625_resume.

Module lin3e629_resume.
Import Individual62 lin3r_rules lin3e595_calls lin3e514_deficit lin3e549_bounds lin3e551_gap lin3e555_age lin3e221_loop lin3e525_bridge lin3e525_depth
 lin3e614_lift lin3e614_run lin3e617_path lin3e617_lift.
Local Open Scope nat_scope.
Local Opaque resumeAt freeAt ageBase.
Theorem resume_root n Fb R D C g j w x z c :
 let k:=level n in let h:=clockAt D (S j) in
 4<=k -> lin3e595_calls.callsOK k x -> h<=x ->
 resumeAt k h z -> callers D (upstairs k) (ageBase k) (List.tl z) C g (S j) w ->
 freeAt n Fb R (S (callDate (h-1))) z c ->
 exists dst,c -[tm]->+ dst /\ lin3e617_lift.pending n Fb R D C g (S j) w dst.
Proof.
 intros k h K X L Start T H.
 replace (S (callDate (h-1))) with (launch h) in H by
   (unfold launch,callDate,h;destruct D;cbn [clockAt];unfold lin3e565_seed.thirdDate;lia).
 destruct (resume_calls k h x 0 z (List.tl z) K X ltac:(lia) Start ltac:(repeat split))
   as (s & Run & End & Eq).
 rewrite Nat.add_0_r in End.
 pose proof (lin3e595_calls.calls_room n x (callDate h) X ltac:(unfold callDate;lia)) as B.
 assert (J:launch h+3=callDate h) by (unfold launch,callDate;lia).
 destruct (run_flat n Fb R (launch h) 2 false 0 z false s c
    (earlier_room n (launch h+3) (callDate h) ltac:(lia) B) Run H) as (dst & P & F).
 rewrite J in F. exists dst. split;[exact P|]. exists s.
 split;[exact End|]. rewrite Eq. exact (conj T F).
Qed.
End lin3e629_resume.

Module lin3e636_short.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e221_loop lin3e233_mark lin3e279_rows lin3e521_scale lin3e529_join lin3e540_touch lin3e549_bounds lin3e565_seed
 lin3e582_flow lin3e595_calls lin3e615_cross lin3e615_edit lin3e615_root lin3e617_lift lin3e617_path lin3e619_top lin3e625_resume lin3e625_root
 lin3e626_direct lin3e626_kind lin3e626_leaf lin3e628_ratio lin3e629_hit lin3e629_resume lin3e91_chain lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque child_size paidRows.
Section Far. Context {ic:lin3e476_step.Far}.
(* At a stable suffix the digit is the negated leaf reading modulo four.
   The waiting rows see the payment, independently of the kind of suffix. *)
Theorem inner_request n D P g j t w s p R C h c x :
 let k:=level n in let Fb:=Fb1R (S n) in let q:=S (Pnx C) in
 4<=k -> lin3e595_calls.callsOK k x -> clockAt D (S j)<=x -> due D (S j) ->
 w<>[] -> stableSize s p q -> suffix s p=den R 0inf ->
 lin3e617_lift.pending n Fb R D P g j t c ->
 routeAt P (g j) true (dbHeight C h) t false (dvHeight C h) w ->
 exists rho Rt v dst,digitAt k D j t rho /\ rho<4 /\ suffix (nextKind s rho) (nextSize s p q rho)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\
 lin3e617_lift.pending n Fb Rt D P g (S j) (paidRows v w) dst.
Proof.
 intros k Fb q K X L B N Size Rear H T.
 destruct (expose_request _ _ _ _ _ _ _ _ _ _ _ _ _ K X L H B T)
   as (mid & Path & z & a & Free & Call & Step & U & Top).
 destruct (open_plan _ _ _ _ _ _ Step) as (d & ds & row & ss & J & A & _ & Eq & Y & Ez).
 rewrite Eq in Call,Free,Top. rewrite Ez in U.
 set (u:=clockAt D (S j)-1) in *. set (Q:=callDate u) in *.
 set (rho:=bres (leafReading (d::ds) (row::ss) (atDate k Q))).
 assert (Digit:digitAt k D j t rho).
 { intro Emp. specialize (Top Emp). subst D. unfold rho,Q,u.
   unfold Q,u in A. replace (clockAt [] (S j)-1) with j in A |- * by (cbn [clockAt];lia).
   exists d,ds,row,ss. exact (conj J (conj A (conj Top eq_refl))). }
 (* The child width fixes the contact guard for the whole short path. *)
 pose proof (same_child _ _ _ Y) as Width.
 assert (Guard:directGuard s p (child_size (d::ds))).
 { rewrite Width. unfold stableSize,q in Size. unfold directGuard,scales3,lin3e292_room.separation.
   destruct s;cbn [slack] in Size;lia. }
 pose proof (calls_room n x Q X ltac:(unfold Q,u,callDate;lia)) as Room.
 destruct (read_exit false n Fb Q d ds row ss R mid (payBand p q)
             (suffix (nextKind s rho) (nextSize s p q rho)) Room J A Free)
   as (Rt & v & out & Tail & Band & Run & End).
 { intros l src Mid Cap Hold. rewrite <-Rear in Hold. unfold q. rewrite <-Width.
   exact (direct_leaf s p _ _ _ _ _ Guard Mid Cap Hold). }
 (* Update the last gap and restore the waiting callers above it. *)
 pose proof (regular_limit k x Q K X ltac:(unfold Q,u,callDate;lia)) as Limit.
 destruct (paid_callers _ _ _ _ _ _ _ _ v U N) as [More Paid].
 pose proof (carried_head k u d ds row ss _ K Limit Call J A More) as Head.
 destruct (resume_paid _ _ _ v Head More) as [Rest Rows]. fold Q in Rows. fold k in Paid.
 rewrite <-Rows in Paid.
 replace (S u) with (clockAt D (S j)) in Rest by (unfold u;destruct D;cbn [clockAt];unfold thirdDate;lia).
 destruct (resume_root n Fb Rt D P g j (paidRows v w) x _ out K X L Rest Paid) as (dst & Move & Next).
 { unfold newRows. rewrite (change_token _ _ _ _ _ _ _ A). exact End. }
 destruct (bres_spec (leafReading (d::ds) (row::ss) (atDate k Q))) as (_ & _ & Low).
 exists rho,Rt,v,dst. refine (conj Digit (conj Low (conj Tail (conj Band (conj _ Next))))).
 exact (evstep_progress_trans _ _ _ _ Path (progress_trans _ _ _ _ Run Move)).
Qed.
End Far.
End lin3e636_short.

Module lin3e623_detail.
Import Individual62 lin3e229_hit lin3e41_tow lin3e521_scale lin3e552_scan lin3e93_sweep lin3e614_seed lin3e619_place lin3e619_guard lin3e617_path
 lin3e617_lift lin3e221_loop lin3r_rules lin3e619_short lin3e583_pass lin3e636_short lin3e629_hit lin3e626_kind lin3e628_ratio lin3e91_chain lin3e615_edit
 lin3b2_rle.
Local Open Scope nat_scope.
Local Opaque p4 hitY.
Section Far. Context {ic:lin3e476_step.Far}.
(* The first short contact, including payment, for an arbitrary chain of callers. *)
Theorem detailed_request n R ds d g u c x p z s a :
 let Fb:=Fb1R (S n) in
 let k:=level n in let P:=dP d in
 4<=k -> lin3e595_calls.callsOK k x -> clockAt ds 3<=x ->
 lin3e617_lift.pending n Fb R ds P g 1 (merged P (g 0) u) c ->
 due ds 3 -> armed d u (g 0) (g 1) (g 2) z -> shortInterval P (g 0) u ->
 (4*hitY P (g 0%nat) (g 1%nat) z<=p4 (2*S P+2))%Z -> spacing P p ->
 stableSize s a (S (lin3e20_zone.Pnx P)) -> suffix s a=den R 0inf ->
 exists v rho Rt b dst,digitAt k ds 2 (readyPair P (g 0) (g 1) u) rho /\ rho<4 /\
  suffix (nextKind s rho) (nextSize s a (S (lin3e20_zone.Pnx P)) rho)=den Rt 0inf /\
  payBand a (S (lin3e20_zone.Pnx P)) b /\ c -[tm]->+ dst /\
  lin3e617_lift.pending n Fb Rt ds P g 3 (paidRows b v) dst /\
  observed P (g 2) (readyPair P (g 0) (g 1) u) v /\ v<>[] /\ List.tl v=[].
Proof.
 intros Fb k P K X H T B A J U S0 Size Rear.
 pose proof A as (_ & Seed & L & F & _).
 assert (M:routeActions P g 1 1 false 0 (merged P (g 0) u) false 0 (readyPair P (g 0) (g 1) u)).
 { exists false,0,(readyPair P (g 0) (g 1) u).
   split;[exact (place_visit _ _ _ _ _ _ Seed L F)|]. repeat split. }
 destruct (advance_calls n Fb R ds P g 1 _ c x 1 _ K X
   (Nat.le_trans _ _ _ (lin3e619_join.earlier_clock ds 2 3 (le_S _ _ (le_n 2))) H)
   (le_n 1) T (lin3e619_join.paid_prefix ds 2 3 ltac:(lia) B) M) as (b & Run & N).
 destruct (short_pair _ _ _ _ _ _ p A J U S0) as (v & V & At).
 destruct (inner_request n ds P g 2 _ v s a R P p b x K X H B (proj1 (proj2 At)) Size Rear N V)
   as (rho & Rt & value & dst & Dig & Low & Tail & Pay & Path & Done).
 exists v,rho,Rt,value,dst. refine (conj Dig (conj Low (conj Tail (conj Pay _)))).
 exact (conj (progress_trans _ _ _ _ Run Path) (conj Done At)).
Qed.
End Far.
End lin3e623_detail.

Module lin3e673_free.
Import lin3e221_loop lin3r_rules lin3e223_place lin3e525_bridge lin3e525_relay lin3e610_shift lin3e672_lean lin3e227_relay lin3e369_relay lin3h05_origin
 lin3h07_shift lin3e540_touch.
Local Open Scope nat_scope.
Local Opaque upperP freeAtO.
Theorem walk_budgetO o n Fb R Q z c T post :
 let k:=level n in
 first_dateO o k<=Q -> budgetO o n Q -> freeAtO o n Fb R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n Fb T (S Q) post dst.
Proof.
 intros k L Budget H W.
 pose proof H as A0. rewrite (free_mature o n Fb R Q z c L) in A0. unfold matureO,RelayAt in A0.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A0))))) as Next. clear A0.
 replace (nextEight (indexO o Q)) with (indexO o Q+8) in Next by (unfold nextEight;lia).
 replace (twoExtra (countO o Q)) with (S (S (countO o Q))) in Next by (unfold twoExtra;lia).
 apply (walk_shift o n Fb R Q z c T post H W). intros s x Bs ts r C G V Gap.
 exact (shift_budgetO o n Fb Q s x Bs ts r T post L Budget Next C G V Gap).
Qed.
Theorem free_walkO o n Fb R Q z c T post :
 let k:=level n in
 roomAtO o n Q -> freeAtO o n Fb R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n Fb T (S Q) post dst.
Proof.
 intros k Room H W. apply (walk_shift o n Fb R Q z c T post H W). intros s x Bs ts r C G V Gap.
 exact (shift_roomO o n Fb Q s x Bs ts r T post Room C G V Gap).
Qed.
Theorem free_walk n Fb R Q z c T post :
 let k:=level n in
 roomAt n Q -> freeAt n Fb R Q z c ->
 walks (upperP k) (atDate k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAt n Fb T (S Q) post dst.
Proof. intros k Room. exact (free_walkO false n Fb R Q z c T post Room). Qed.
End lin3e673_free.

Module lin3e673_carry.
(* the walk of the parent, from the child of its row and the walk above the child *)
Import lin3r_rules lin3b1_jump lin3e11_inv lin3e276_trail lin3c9_glue lin3e41_tow lin3e230_cost lin3e257_gate lin3e257_div lin3r_round lin3e9_unit lin3e9_inv
 lin3e9_ret lin3e20_asc lin3e20_zone lin3e34_tr lin3e223_place lin3e277_balance lin3e280_gap lin3e525_tick lin3e526_child lin3e661_stack lin3e672_lean.
Local Open Scope nat_scope.
Local Opaque token thirdGap bigToken.
Lemma parent_from P r Gs rs g gf x z R w T : (0<=thirdGap P gf)%Z ->
 (forall s n Y, (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=r)%Z -> childOf P x g gf Gs (left_labels P rs r) s n Y) ->
 walks (Pnx P) (further P x g gf) z R w T ->
 walks P r ((Gs,Some g,Some gf)::z) R ((gapsOf P (removelast (newL P r rs))++[(Z.to_N (token P x g)-2)%N],None,None)::w) T.
Proof.
 intros U H Child X Y s n S0 E B l.
 destruct (H s n Y S0 ltac:(lia)) as (Bs & u & m & Labels & Ge & M & Path). pose proof (proj1 M) as J.
 assert (A:(Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (bOf (S (Pnx P)) u)=further P x g gf)%Z).
 { unfold further. rewrite Z2N.id by exact U. rewrite (measured_bill P x _ _ _ M). reflexivity. }
 specialize (Child (Z.of_N (bigToken u m)) (Z.to_N (thirdGap P gf)) u m J eq_refl ltac:(lia)). rewrite N2Z.id in Child.
 destruct (Child (ls l (btoks Bs))) as (Us & b & R0 & Run & Ge2 & V & Gap).
 exists (Us++Bs),b,R0. split.
 - refine (progress_trans _ _ _ _ (Path l (runsZ (Pnx P) z R)) _). unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
 - split;[apply Forall_app;exact (conj Ge2 Ge)|]. split;[exact V|]. rewrite gapsR_app,Gap,<-E,N2Z.id.
   pose proof (proj2 (proj2 M)) as Pay. change (Z.of_N (bigToken u m)=token P x g) in Pay. rewrite <-Pay,N2Z.id.
   exact (restore_row _ _ _ _ _ _ (bigToken u m) (runsZ (Pnx P) w T) Labels).
Qed.
Theorem parent_walk d r rs G g gf z R w T :
 let P:=dP d in let x:=lastPaid P r rs in
 readyRow d r rs G g gf ->
 walks (Pnx P) (further P x g gf) z R w T ->
 walks P r (lvOf P (rs,G,Some g,Some gf)::z) R
 (lvOf P (afterCarry P r rs g)::w) T.
Proof.
 intros P x H Child. pose proof (proj2 (proj2 (proj1 H))) as L. change (x=outR d r (length rs)) in L.
 rewrite L in Child. unfold afterCarry,lvOf. fold x. rewrite L.
 exact (parent_from P r _ rs g gf _ z R w T (proj2 (proj2 (proj2 H))) (fun s n Y S0 E=>route_child d r rs G g gf s n Y H S0 E) Child).
Qed.
Theorem stack_walk depth P r z C a w paid R post T :
 repaid depth P r z C a w paid ->
 walks C a w R post T -> walks P r z R (paid++post) T.
Proof.
 intro H. induction H as [P r z|depth d r rs G g gf z C a w paid P x Ready H IH].
 - exact (fun X=>X).
 - intro Y. exact (parent_walk _ _ _ _ _ _ _ _ _ _ Ready (IH Y)).
Qed.
End lin3e673_carry.

Module lin3e674_pass.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e42_fast lin3e570_lift lin3e570_row lin3e570_slots lin3e582_flow lin3e583_lift lin3e583_pass
 lin3e672_lean lin3e673_carry.
Local Open Scope nat_scope.
Theorem walk_four d r h G z Rt Tail t v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 walks (Pnx (dP d)) (sentAt d r h G) t Rt v Tail ->
 exists w s,routeActions (dP d) (rowIn d r) h 3 false 0 z false 0 s /\
   walks (dP d) (rowIn d r (h+3)) s Rt w Tail /\ List.tl w=v /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E V. destruct (four_rows d r h G z false 0 t H F E) as (W & Q & P & C & K). destruct (K R) as [(L & A & _) I0].
 unfold sentAt in V. rewrite <-P in V. rewrite (proj2 (proj2 Q)) in L.
 eexists _,_. exact (conj (route_include _ _ _ _ _ _ _ _ _ _ W) (conj (parent_walk d _ _ _ _ _ _ _ _ _ (conj Q (conj (conj eq_refl C) (conj L A))) V) (conj eq_refl (I0 v)))).
Qed.
End lin3e674_pass.

Module lin3e674_lift.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_chain lin3e570_ready lin3e570_row lin3e583_block lin3e583_pass lin3e672_lean lin3e674_pass.
Local Open Scope nat_scope.
Lemma walking_parent d r h z Rt Tail t v :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z t ->
 walks (Pnx (dP d)) (childClock d r h) t Rt v Tail ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 false 0 z false 0 s /\
   walks (dP d) (rowIn d r (thirdDate h+3)) s Rt w Tail /\
   overRow d r (S h) w v.
Proof.
 intros R F T V. destruct (row_up d r h R F) as (Od & G & Q & K & E). unfold overRow in *. rewrite <-Q in V. rewrite E,<-K.
 destruct (walk_four d r _ _ z Rt Tail t v R Od G T V) as (w & s & A & B & _ & O). exists s,w. exact (conj A (conj B O)).
Qed.
End lin3e674_lift.

Module lin3e674_root.
Import Individual62 lin3e595_calls lin3e223_place lin3e255_tick lin3e514_deficit lin3e540_touch lin3e546_gate lin3e549_bounds lin3e555_age lin3e578_head
 lin3e583_call lin3e672_lean lin3e673_carry lin3e625_root lin3e614_lift.
Local Open Scope nat_scope.
Theorem walk_root ka u z Rt Tail w :
 4<=ka -> rootCall ka u z -> rootLimit ka (callDate u) ->
 walks (upstairs ka) (ageBase ka u) (List.tl z) Rt w Tail ->
 exists v,walks (upperP ka) (atDate ka (callDate u)) z Rt v Tail /\ List.tl v=w /\ resumeAt ka (S u) v.
Proof.
 intros K T L V.
 destruct (proj1 T) as (rs & G & a0 & f & t & -> & _).
 destruct (call_terms _ _ _ _ _ _ _ K T L) as (g & gf & i & h & k & -> & -> & -> & B & Scan & Pay & E).
 rewrite E in V.
 pose proof (proj2 (proj2 Scan)) as H. change (lin3e41_tow.dP (root ka i h k)) with (upperP ka) in H.
 rewrite H in Pay.
 pose proof (parent_walk (root ka i h k) (atDate ka (callDate u)) rs _ g gf t Rt w Tail
   (conj Scan (conj (conj eq_refl B) (conj (proj1 (prior_pay _ _ _ _ Pay)) (proj1 (proj2 (prior_pay _ _ _ _ Pay)))))) V) as Mark.
 eexists. split;[exact Mark|]. split;[reflexivity|].
 exact (call_rest ka u rs _ g gf t w K T L).
Qed.
End lin3e674_root.

Module lin3e739_lower.
Import Individual62 lin3e570_slots lin3e41_tow lin3e20_zone lin3e42_fast lin3e626_kind lin3e572_short lin3e536_flow lin3e630_seed lin3e739_bound
 lin3e739_pay lin3e227_upper lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque sentAt.
Lemma paid_loose d r h v p :
 let P:=dP d in let C:=Pnx P in let q:=S C in
 let u:=sentAt d r h (N.of_nat v) in
 RegA P -> 20<=p -> payBand p q v -> fourFund d r h -> narrowSeed C u ->
 looseBand C (Z.to_N (u-tollL C)).
Proof.
 intros P C q u R L B [F T] N.
 destruct (price_cap d r h (F h ltac:(lia))) as [A J].
 destruct (price_cap d r (S h) (F (S h) ltac:(lia))) as [D E].
 pose proof (loose_lower P p v _ _ _ _ R L B A J D E (proj1 T) (proj1 (proj2 T))) as Z0.
 change (p4 C<=u-tollL C)%Z in Z0.
 unfold narrowSeed in N. unfold looseBand. rewrite Z2N.id by lia. lia.
Qed.
End lin3e739_lower.

Module lin3e596_reserve.
Import Individual62 lin3e20_zone lin3e35_kap lin3e233_train lin3e366_train lin3e371_end lin3e476_step lin3e514_deficit lin3e521_scale lin3e564_request
 lin3e565_seed lin3e573_guard.
Local Open Scope nat_scope.
Lemma successive_height P p :
 dvHeight P p=p+6*P+17.
Proof. unfold dvHeight,dbHeight,endHeight,sizeD,z3,Pnx,PEof. lia. Qed.
Lemma reserve_prices k :
 riseHeight k=jump_at k+6*upstairs k+17 /\
 nextHeight k=riseHeight k+6*thirdSize k+17.
Proof. split;apply successive_height. Qed.
End lin3e596_reserve.

Module lin3e681_scale.
Import Individual62 lin3e20_zone lin3e35_kap lin3e38_lvl lin3e476_step.
Local Open Scope nat_scope.
Lemma show_PL k i : PL k (S i)=Pnx (PL k i).
Proof. reflexivity. Qed.
End lin3e681_scale.

Module lin3e684_depth.
Import Individual62 lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e209_supply lin3e223_place lin3e359_end lin3e373_cost lin3e476_step lin3e514_deficit
 lin3e565_seed lin3e573_guard lin3e584_plan lin3e584_row lin3e596_reserve lin3e521_scale lin3e681_scale.
Local Open Scope nat_scope.
Local Opaque P0K altitude.
Lemma price_at k z : dP (profile k z)=PL k (4+z).
Proof. reflexivity. Qed.
Lemma altitude_line k z :
 altitude k z+3*P0K k=2*PL k (4+z)+z+1.
Proof.
 induction z as [|z IH].
 - change (nextHeight k+3*P0K k=2*PL k 4+0+1).
   pose proof (jump_formula k) as J. fold (jump_at k) in J.
   destruct (reserve_prices k) as [A B].
   unfold next_size,end_size,tsize in J.
   unfold thirdSize,upstairs,upperP,Pnx,PK in A,B.
   cbn [PL]. unfold Pnx,PK. lia.
 - change (dvHeight (dP (profile k z)) (altitude k z)+3*P0K k=2*PL k (4+S z)+S z+1).
   rewrite successive_height,price_at,(Nat.add_succ_r 4 z),show_PL. unfold Pnx. lia.
Qed.
End lin3e684_depth.

Module lin3h81_walk.
Import lin3e673_free lin3e221_loop lin3r_rules lin3e20_asc lin3e20_zone lin3e223_place lin3e661_stack lin3e672_lean lin3e673_carry lin3e368_origin
 lin3h05_origin.
Local Open Scope nat_scope.
Local Opaque upperP freeAtO.
Theorem walk_paidO o n Fb Q depth z R c C x w paid pre post B T :
 let k:=level n in let P:=upperP k in let r:=atDateO o k Q in
 (Q<first_dateO o k -> origin o<=Q) -> roomAtO o n Q -> freeAtO o n Fb R Q z c ->
 repaid depth P r z C x w paid ->
 runsZ C w R=runsZ C pre B -> walks C x pre B post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n Fb T (S Q) (paid++post) dst.
Proof.
 intros k P r Young Room H Pay E W.
 assert (U:walks C x w R post T).
 { intros X G s m A F V l. unfold lin3e30_carry.WalkResult,Arr,denZ at 1. rewrite E. exact (W X G s m A F V l). }
 exact (free_walkO _ _ _ _ _ _ _ _ _ Room H (stack_walk _ _ _ _ _ _ _ _ _ _ _ Pay U)).
Qed.
End lin3h81_walk.

Module lin3e762_edge.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e584_row lin3e684_depth.
Local Open Scope nat_scope.
Local Opaque profile dP Pnx.
Lemma both_regular k i : 4<=k ->
 RegA (dP (profile k i)) /\ RegA (Pnx (dP (profile k i))).
Proof.
 intro K. rewrite price_at. split;[apply regA_PL;lia|exact (regA_PL k (S (4+i)) ltac:(lia))].
Qed.
End lin3e762_edge.

Module lin3e630_paid.
Import Individual62 lin3e626_kind lin3e615_edit lin3e552_start lin3e552_scan lin3e552_keep lin3e569_track lin3e570_row lin3e570_lift lin3e41_tow
 lin3e42_fast lin3e288_class lin3e227_room lin3e274_return lin3e213_train lin3e216_room lin3e20_zone lin3e558_quiet lin3e551_read lin3e34_tr.
Local Open Scope nat_scope.
Lemma settle_ledger P l c r h w v :
 onLedger P l c r h w -> h mod 2=1 -> List.tl w=[] ->
 onLedger P l c r h (paidRows v w) /\ visible (paidRows v w)=(h/2,N.of_nat v,None,None).
Proof.
 intros [(rs & G & a & b & t & -> & S0 & L & U & T) E] H F.
 change (t=[]) in F. subst t. unfold exactCount in E. rewrite visible_row in E.
 pose proof (Nat.div_mod h 2 ltac:(lia)).
 destruct a;cbn [spare] in E;[lia|].
 rewrite paid_leaf. split.
 - split.
   + exists rs,(N.of_nat v),(@None N),(@None N),(@nil lev). split;[reflexivity|]. exact (conj S0 (conj L (conj U T))).
   + unfold exactCount. rewrite visible_row. exact E.
 - rewrite visible_row. replace (length rs) with (h/2) by lia. reflexivity.
Qed.
Lemma after_payment d r h z w v p :
 let P:=dP d in
 RegA P -> LvD d -> h mod 2=1 -> present d r (h-1) z ->
 observed P (rowIn d r (h-1)) z w -> List.tl w=[] ->
 payBand p (S (Pnx P)) v ->
 emptySlots d r h (N.of_nat v) (paidRows v w) [].
Proof.
 intros P R D H [[A B] C] O T [Y U].
 assert (N:z<>[]) by (destruct A as (rs & G & a & b & t & -> & _);discriminate).
 pose proof (conj (keep_record _ _ _ _ _ _ _ (proj1 (proj2 D)) A O)
   (keep_count _ _ _ _ _ N B O)) as M.
 replace (S (h-1)) with h in M by (clear - H;pose proof (Nat.div_mod h 2 ltac:(lia));lia).
 destruct (settle_ledger _ _ _ _ _ _ v M H T) as [L F].
 split.
 - split;[exact L|]. unfold stocked. rewrite F.
   change (B0of P (dM d)<=Z.of_N (N.of_nat v))%Z.
   apply large_B0;[exact R|exact (max_width d D)|].
   pose proof (lin3e274_return.next_scale P).
   pose proof (compare_p4 (S (Pnx P)) (p+S (Pnx P)) ltac:(lia)).
   pose proof (four_pos P). nia.
 - split;[exact F|]. destruct w as [|x [|y t]];try reflexivity;discriminate.
Qed.
End lin3e630_paid.

Module lin3e638_origin.
Import lin3r_rules lin3e626_kind lin3e20_zone lin3e41_tow lin3b2_rle lin3e631_shape lin3e570_row lin3e570_lift lin3e636_base.
Local Open Scope nat_scope.
Local Opaque rowIn emptySlots widthBudget payBand nextKind nextSize.
Section Far. Context {ic:lin3e476_step.Far}.
Definition postShort n D d r s p rho b c :=
 let P:=dP d in let q:=S (Pnx P) in
 widthBudget s p q (S b) /\ rho<4 /\
 exists R v t,suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q v /\ emptySlots d r 3 (N.of_nat v) t [] /\
 clockState n D P (rowIn d r) R 3 t c.
End Far.
End lin3e638_origin.

Module lin3e614_route.
Import lin3e20_zone lin3e536_flow lin3e41_tow lin3e42_fast lin3e537_cross lin3e570_row lin3e570_slots lin3e570_lift lin3e570_ready lin3e570_chain
 lin3e583_pass lin3e583_block lin3e583_chain lin3e261_birth lin3e614_save lin3e614_seed lin3e614_gate.
Local Open Scope nat_scope.
Theorem wide_route d r v f z a p :
 let P:=dP d in let u:=sentAt d r 5 (N.of_nat v) in let x:=childClock d r 0 in
 RegA P -> dP f=Pnx P -> RegA (dP f) -> loneAdmission f x ->
 (forall i,i<=1 -> routePaid d r i) -> wideCredit P v ->
 emptySlots d r 5 (N.of_nat v) z [] ->
 seedRoom f u /\ ~narrowSeed (Pnx P) u /\
 exists w,routeActions P (rowIn d r) 5 8 a p z a p w /\
 overRow d r 1 w (merged (Pnx P) x u).
Proof.
 intros P u x R E RF A L Y T.
 destruct (wide_child d r v f z a p R E RF (proj1 (proj1 A)) (L 0 ltac:(lia)) Y T)
   as (U & N & s & Run & Slots).
 pose proof (paid_merge f u x a p U A) as C. rewrite E in C.
 destruct (route_one d r 0 s _ a p a p _ R L Slots C) as (w & W & V).
 split;[exact U|]. split;[exact N|]. exists w. split;[|exact V].
 exact (route_join P (rowIn d r) 5 4 4 a p z a p s a p w Run W).
Qed.
End lin3e614_route.

Module lin3e623_chain.
(* Keep the actual caller list. Its first deadline gives the duration of the
   return, and prepending a caller multiplies that duration by four. *)
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e565_seed lin3e570_row lin3e570_lift lin3e570_ready lin3e570_chain lin3e583_pass
 lin3e583_block lin3e614_save lin3e614_tower lin3e617_path lin3e583_chain lin3e570_slots lin3e614_route lin3e614_seed.
Local Open Scope nat_scope.
Definition plannedCalls ds C g u P f h z :=
 exists q w, h+q=clockAt ds 1 /\
   callers ds P f w C g 1 (merged C (g 0) u) /\
   forall a p,routeActions P f h q a p z a p w.

Lemma first_caller d r v f z :
 RegA (dP d) -> dP f=Pnx (dP d) -> RegA (dP f) ->
 loneAdmission f (childClock d r 0) ->
 (forall i,i<=3 -> routePaid d r i) -> wideCredit (dP d) v ->
 emptySlots d r 5 (N.of_nat v) z [] ->
 plannedCalls [(d,r)] (dP f) (childClock d r) (sentAt d r 5 (N.of_nat v)) (dP d) (rowIn d r) 5 z.
Proof.
 intros R E F A B L T.
 destruct (wide_route d r v f z false 0 R E F A (fun i J=>B i ltac:(lia)) L T)
    as (_ & _ & w & Run & O).
 exists 8,w. split;[reflexivity|]. split.
 - rewrite E. exact (oneCaller d r [] w _ _ _ 1 _ R O (noCaller _ _ _ _)).
 - intros a p. exact (relabel _ _ _ _ _ _ _ _ _ _ _ Run).
Qed.

Lemma add_caller ds C g u d r h z t :
 RegA (dP d) ->
 (forall i,i<=clockAt ds 1 -> routePaid d r i) ->
 overRow d r h z t ->
 plannedCalls ds C g u (Pnx (dP d)) (childClock d r) h t ->
 plannedCalls ((d,r)::ds) C g u (dP d) (rowIn d r) (thirdDate h) z.
Proof.
 intros R B T (q & w & E & A & U).
 destruct (route_chain d r h q z t false 0 false 0 w R
   (fun i J=>B i ltac:(lia)) T (U false 0)) as (s & Run & O).
 exists (4*q),s. split;[cbn [clockAt];rewrite <-E;unfold thirdDate;lia|]. split.
 - apply (oneCaller d r ds s w _ _ _ _ R);[rewrite <-E;exact O|exact A].
 - intros a p. exact (relabel _ _ _ _ _ _ _ _ _ _ _ Run).
Qed.
End lin3e623_chain.

Module lin3e623_lift.
Import lin3e583_chain lin3e41_tow lin3e565_seed lin3e566_weight lin3e570_row lin3e570_ready lin3e572_step lin3e582_flow lin3e572_depth lin3e583_depth
 lin3e583_pass lin3e614_save lin3e615_edit lin3e615_parent lin3e599_lift lin3e617_path lin3e619_join lin3e623_chain.
Local Open Scope nat_scope.
Definition callPlan C g send x v q p e ds P :=
 S q<=limit x /\ clockAt ds 10<=limit x /\ due ds 10 /\
 exists z w,routeDepth x v q true p z /\
   routeAt (dP (desc x)) (rowIn (desc x) (base x) q) true p z false e w /\
   w<>[] /\ forall y,wideCredit P y ->
     plannedCalls ds C g (send y) (dP (desc x)) (rowIn (desc x) (base x)) (S q) (paidRows y w).
Theorem call_lift C g send i x y v :
 routeLink i x y -> routeFrom x i v ->
 exists u,routeFrom y i u /\ forall q p e ds P,
   callPlan C g send y u q p e ds P ->
   callPlan C g send x v (parentDate q) p e ((desc x,base x)::ds) P.
Proof.
 intros (D & E & H & B) T.
 destruct (route_successor _ _ _ _ _ _ _ _ D B T) as (u & U & V).
 exists u. split;[unfold routeFrom;rewrite E,H;exact U|].
 intros q p e ds P (Q & Limit & Due & z & w & A & R & N & Grow).
 unfold routeDepth in A. rewrite E,H in A.
 destruct (V q true p z ltac:(lia) A) as (s & S0 & J).
 destruct B as (M & _ & _ & _ & _ & F & Y & _).
 unfold callPlan. cbn [clockAt due]. unfold thirdDate in Y.
 split;[unfold parentDate,thirdDate;lia|]. split;[unfold thirdDate;lia|].
 split;[split;[intros h Z;apply F;lia|exact Due]|].
 destruct D as (I0 & L & K).
 assert (Clock:rowIn (desc y) (nextBase (desc x) (base x))=childClock (desc x) (base x)).
 { unfold rowIn,childClock,childTerm,nextBase. rewrite L,K. reflexivity. }
 rewrite E,I0,Clock in R,Grow.
 destruct (upper_receipt _ _ q _ p _ e _ M (fun l Z=>F l ltac:(lia)) J R)
    as (a & b & Z0 & W & _ & O).
 exists a,b. split.
 - apply (route_join _ _ 0 (thirdDate q) 3 _ _ _ _ _ _ _ _ _ S0). exact Z0.
 - split;[exact W|]. split.
   + intro B. subst b. exact (N (eq_sym (proj2 (proj2 O)))).
   + intros t L0. pose proof (earlier_clock ds 1 10 ltac:(lia)).
     replace (S (parentDate q)) with (thirdDate (S q)) by (unfold parentDate,thirdDate;lia).
     exact (add_caller ds C g (send t) (desc x) (base x) (S q) (paidRows t b) (paidRows t w) M
       (fun l Z=>F l ltac:(lia)) (paid_parent _ _ _ _ _ t O N) (Grow t L0)).
Qed.
End lin3e623_lift.

Module lin3e688_lift.
Import lin3e617_path lin3e596_reserve lin3e572_depth lin3e583_depth lin3e599_lift lin3e623_lift.
Local Open Scope nat_scope.
Fixpoint prefix (rows:nat->rowData) depth : chain :=
 match depth with
 | 0=>[]
 | S j=>prefix rows j ++ [(desc (rows j),base (rows j))]
 end.

Theorem stack_projection C g send I (rows:nat->rowData) depth v :
 (forall j,j<depth -> height (rows (S j))+3<=I -> routeLink I (rows j) (rows (S j))) ->
 height (rows depth)+3<=I -> routeFrom (rows 0) I v ->
 exists u,routeFrom (rows depth) I u /\ forall q p e ds P,
 callPlan C g send (rows depth) u q p e ds P ->
 callPlan C g send (rows 0) v (Nat.iter depth parentDate q) p e (prefix rows depth ++ ds) P.
Proof.
 intros L H T. induction depth as [|d IH].
 - exists v. split;[exact T|]. intros q p e ds P A. exact A.
 - pose proof (L d ltac:(lia) H) as Last.
   pose proof (proj1 (proj2 (proj2 Last))) as E0. rewrite successive_height in E0.
   destruct (IH (fun j J=>L j ltac:(lia)) ltac:(lia)) as (u & U & F).
   destruct (call_lift C g send _ _ _ _ Last U) as (y & Y & B).
   exists y. split;[exact Y|]. intros q p e ds P A.
   rewrite Nat.iter_succ_r. cbn [prefix]. rewrite <-app_assoc.
   exact (F _ _ _ _ _ (B _ _ _ _ _ A)).
Qed.
End lin3e688_lift.

Module lin3e623_resume.
Import Individual62 lin3r_rules lin3e595_calls lin3e514_deficit lin3e549_bounds lin3e550_first lin3e551_gap lin3e555_age lin3e221_loop lin3e525_bridge
 lin3e525_depth lin3e614_lift lin3e614_run lin3e623_chain lin3e617_lift lin3e617_path lin3e614_seed lin3e619_join.
Local Open Scope nat_scope.
Local Opaque firstPrice resumeAt lin3e578_head.rootCall freeAt ageBase lin3e223_place.upperP lin3e540_touch.atDate.
Theorem resume_three n Fb R C g send ds u x z c :
 let k:=level n in
 4<=k -> lin3e595_calls.callsOK k x -> clockAt ds 10<=x -> resumeAt k u z ->
 plannedCalls ds C g send (upstairs k) (ageBase k) u (List.tl z) ->
 freeAt n Fb R (launch u) z c ->
 exists dst,c -[tm]->+ dst /\
   lin3e617_lift.pending n Fb R ds C g 1 (merged C (g 0) send) dst.
Proof.
 intros k K X L Start T H.
 destruct T as (q & w & E & W & A).
 assert (Lim:u+q<=x) by (pose proof (earlier_clock ds 1 10 ltac:(lia));lia).
 destruct (resume_calls k u x q z w K X Lim Start (A false 0)) as (s & Run & End & Eq).
 pose proof (lin3e595_calls.calls_room n x (callDate (u+q)) X ltac:(unfold callDate;lia)) as B.
 assert (J:launch u+(3+4*q)=callDate (u+q)) by (unfold launch,callDate;lia).
 assert (Less:launch u+(3+4*q)<=callDate (u+q)) by lia.
 destruct (run_flat n Fb R (launch u) (2+4*q) false 0 z false s c
    (earlier_room n _ _ Less B) Run H) as (dst & P & F).
 change (freeAt n Fb R (launch u+(3+4*q)) s dst) in F. rewrite J in F.
 exists dst. split;[exact P|].
 exists s. rewrite <-E. split;[exact End|]. split;[rewrite Eq;exact W|exact F].
Qed.
End lin3e623_resume.

Module lin3e623_root.
Import Individual62 lin3e476_step lin3e546_gate lin3e549_bounds lin3e550_first lin3e558_chain lin3e559_bill lin3e560_gap lin3e572_depth lin3e572_frame
 lin3e572_real lin3e583_frame lin3e614_lift lin3e614_save lin3e615_edit lin3e555_age lin3e514_deficit lin3e615_root lin3e623_chain lin3e623_lift
 lin3e595_route.
Local Open Scope nat_scope.
Definition resumesThree C g send k h ds P w := forall v,wideCredit P v ->
 resumeAt k (S h) (paidRows v w) /\
 plannedCalls ds C g (send v) (upstairs k) (ageBase k) (S h) (List.tl (paidRows v w)).
Theorem prepare_three C g send k j x h p e ds P0 :
 6<=k -> firstPrice k x -> openingFour k j -> strongPrice (jump_at k) (firstToken k j) ->
 callPlan C g send (secondData k x) (firstSeed k j) h p e ds P0 ->
 rootLimit k (callDate h) /\ plans k j h p e (resumesThree C g send k h ds P0).
Proof.
 intros K X O Y (Lim & _ & _ & t & u & A & V & N & G). change (S h<=x) in Lim.
 pose proof (route_second_path _ _ _ _ _ _ _ A) as Upper.
 cbv beta iota zeta delta [desc base secondData] in V,G.
 rewrite input_second,size_second in G,V.
 destruct (regular_plan k j x h p t e u K X O Y ltac:(lia) Upper V)
   as (R & z & w & D & Step & Rest & W).
 split;[exact R|]. exists z,w. split;[exact D|]. split;[exact Step|].
 intros v Credit. destruct (resume_paid _ _ _ v Rest ltac:(rewrite W;exact N)) as (F & Y0).
 split;[exact F|]. rewrite Y0,W. exact (G v Credit).
Qed.
End lin3e623_root.

Module lin3i14_e621_exit.
(* the payments of the last visit for either far side: the frozen train by lin3i10_pay, the rest by lin3e621_exit *)
Import Individual62 lin3r_rules lin3e605_split lin3e476_step lin3e233_mark lin3e366_train lin3e401_scale lin3e233_train lin3e93_sweep lin3e612_all
 lin3e620_drop lin3e25_body lin3e621_exit.
Local Open Scope nat_scope.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem all_payments bare u q e b c l I j :
 let z:=sizeD q (e-2) in let p:=farSize bare u in let r:=snd (exitRear bare u z (b mod 4)) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 fundedDrop q e b (right_at bare u) c l I j ->
 Fin r /\ exists v dst, 1<=v /\ exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
Proof.
 destruct ic;[destruct bare|].
 - exact (lin3i10_pay.ice_payments u q e b c l I j).
 - exact (lin3e621_exit.all_payments false u q e b c l I j).
 - exact (lin3e621_exit.all_payments bare u q e b c l I j).
Qed.
End Far.
End lin3i14_e621_exit.

Module lin3e626_cross.
Import lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch lin3e233_mark lin3e366_train lin3e394_odd lin3e41_tow lin3e203_ret
 lin3e359_return lin3c3_marker lin3e91_chain lin3e401_scale lin3e233_train lin3e526_stop lin3e525_relay lin3e525_bridge lin3e279_rows lin3b2_rle lin3e615_edit
 lin3e529_join lin3e626_direct lin3e621_exit lin3i14_e621_exit lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e41_tow.zoneT lin3e612_all.exitRear level.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem cross_closed n bare j Q p b c d ds row ss R0 :
 let k:=level n in let r:=atDate k Q in
 let e:=sizeD (child_size (d::ds)) (p-2) in let Rt:=right_at bare j in
 let w:=newRows (d::ds) (row::ss) r p in
 roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (power p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) (p-2)))%Z ->
 dP d=upperP k -> shortPath d ds row ss r -> scales3 (child_size (d::ds)) (p-2) ->
 mk6 *> trainE p b Rt=den R0 0inf ->
 freeAt n (Fb1R (S n)) R0 Q (zoneT (d::ds) (row::ss) []) c ->
 exists R v last,snd (lin3e612_all.exitRear bare j e (b mod 4))=den R 0inf /\
 exitBand j e v /\ c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows v w) last.
Proof.
 intros k r e Rt w Room Min Size (Funds & Top) D Short Scale Eq Free.
 destruct (read_exit false n (Fb1R (S n)) Q d ds row ss R0 c (exitBand j e)
          (snd (lin3e612_all.exitRear bare j e (b mod 4))) Room D Short Free)
   as (R & v & dst & Tail & Price & Run & End).
 2: { exists R,v,dst. unfold w,newRows. rewrite (change_token _ _ _ _ _ _ _ Short).
      exact (conj Tail (conj Price (conj Run End))). }
 intros l src Mid Cap Hold. rewrite <-Eq in Hold.
 destruct (odd_cross _ _ _ _ _ _ _ _ Scale Funds Mid Hold) as (mid & Walk & Drop).
 destruct (lin3i14_e621_exit.all_payments bare j _ p b mid l _ _ Min Scale Size Top
    (conj Cap (conj Mid Drop))) as (FinR & v & dst & _ & Paid & Run & Exit).
 split;[exact FinR|]. exists v,dst.
 exact (conj Paid (conj (evstep_progress_trans _ _ _ _ Walk Run) Exit)).
Qed.
End Far.
End lin3e626_cross.

Module lin3x75_room.
Import lin3r_rules lin3e223_place lin3e20_zone lin3e92_crossz lin3e134_tok lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3v09_head lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent upperP.
Lemma refused_token ka i t :
 3<=ka -> 1<=t -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z -> (tokJ ka (i+2) (t+2)<capK ka)%Z.
Proof.
 intros K T E P. replace (t+2) with (2+t) by lia.
 assert (E2:(0<=lin3e134_tok.expZ (i+2) (2+t))%Z) by (unfold lin3e134_tok.expZ,expOK in *;lia).
 pose proof (lin3e134_tok.cross_Y ka K (i+2) (2+t) ltac:(lia) E2) as C.
 rewrite (lin3e134_tok.Yq_i2 ka K i (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) in C.
 destruct (Z.lt_ge_cases (tokJ ka (i+2) (2+t)) (capK ka)) as [L|L];[exact L|].
 apply C in L. lia.
Qed.
Lemma cap_small ka : (capK ka=8*p4 (PK ka)+27)%Z.
Proof.
 unfold capK. rewrite lin3e83_law.p2_pow,p4_eq.
 replace (4*pK ka+7)%Z with (3+2*Z.of_nat (PK ka))%Z by (unfold pK,PK;lia).
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma room_token ka i t g :
 3<=ka -> 1<=t -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z ->
 (3*p4 (upperP ka)<=Z.of_N g+2)%Z -> exactRoom ka i t g.
Proof.
 intros K T E P G. unfold exactRoom.
 pose proof (refused_token ka i t K T E P) as C. rewrite cap_small in C.
 pose proof (lin3e216_room.compare_p4 (PK ka+4) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
 replace (PK ka+4) with (S (S (S (S (PK ka))))) in U by lia. rewrite !lin3e213_train.fourS in U.
 pose proof (lin3e213_train.four_pos (PK ka)) as F. lia.
Qed.
Local Opaque upperP.
End lin3x75_room.
