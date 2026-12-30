(* 20 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e112_to_e216_room e126_to_e402_gate
 e131_to_f79_base e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e206_to_e482_bill e206_to_e618_low
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e22_to_e57_ev e237_to_xx0_contact e242_to_f44_endv
 e252_to_e620_drop e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow
 e407_to_e490_ten e488_to_e607_rise e494_to_h10_route e495_to_e498_short e50_to_e87_run e516_to_e581_gate e53_to_e231_rear e540_to_e559_prefix
 e558_to_e583_call e560_to_e565_chain e74_to_e96_ind e77_to_e98_inst e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range
 e93_to_e191_boundary e9_to_e16_pi r_to_t_count.
From L3 Require lin3v09_head lin3e540_visit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h12_route.
Import Individual62 lin3r_rules lin3e41_tow lin3e526_stop lin3e281_clear lin3e20_zone lin3e279_rows lin3e233_train lin3e242_limit lin3e242_fall
 lin3e240_guard lin3e537_drive lin3e299_loose lin3e306_contact lin3e539_unwind lin3e233_mark lin3e577_tick lin3h11_token lin3e93_sweep lin3e42_fast
 lin3e560_gap.
Local Open Scope nat_scope.
Definition frozenFee C p x v :=
 let h:=lin3e306_descend.left_gap C v in
 credit4 (PEof C) p (lin3e306_gap.deficit C x h) (contact_mass C x h).
Definition irregularFees := lin3e540_visit.Charges S (fun C=>scales4 (PEof C)) frozenFee lin3h11_token.exitToken.
Definition routeAtD := lin3e540_visit.rowStep irregularFees.
Definition routeActionsD := lin3e583_pass.rowPlan irregularFees.
End lin3h12_route.

Module lin3e614_run.
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e525_depth lin3e525_bridge lin3e525_relay lin3e540_touch lin3e583_pass
 lin3e224_margin lin3e221_next lin3e368_origin lin3h05_origin.
Local Open Scope nat_scope.
Lemma earlier_roomO o n Q J : Q<=J -> roomAtO o n J -> roomAtO o n Q.
Proof. unfold roomAtO,margin,smallIndex,pairsO,indexO,countO. destruct o;cbn [origin];lia. Qed.
End lin3e614_run.

Module lin3e636_ports.
Import lin3b2_rle lin3r_rules lin3e20_zone lin3e540_visit lin3e577_tick.
Local Open Scope nat_scope.
Definition site := nat -> list lev -> Q*tape -> Prop.
Definition visitState := list run -> site.
Definition account := bool -> nat -> site.
Definition canStep F P (f:nat->Z) m E (A:account) :=
 forall j a p z b e w c, j<m -> e<=E ->
 rowStep F P (f j) a p z b e w -> A a p j z c ->
 exists dst,c -[tm]->* dst /\ A b e (S j) w dst.
(* At height zero there is no room for a turn. Supply just the
   physical ascent, then use the same execution proof for every plan. *)
Definition flatVisits P g m (A:visitState) :=
 forall R,canStep regularFees P g m 0 (fun _ _=>A R).
Lemma ascent_steps P (g:nat->Z) m (A:site) :
 (forall j t c v,j<m -> A j t c -> goesUp P (g j) t v ->
    exists dst,c -[tm]->+ dst /\ A (S j) v dst) ->
 canStep regularFees P g m 0 (fun _ _=>A).
Proof.
 intros Walk j a p z b e w c J Cap One Start.
 destruct (lin3e565_chain.flat_step One ltac:(lia)) as (_ & _ & Up).
 destruct (Walk j z c w J Start Up) as (dst & Move & End).
 exists dst. exact (conj (progress_evstep _ _ _ Move) End).
Qed.
End lin3e636_ports.

Module lin3h07_free.
Import lin3e221_loop lin3e223_place lin3e525_relay lin3e636_ports lin3h05_origin.
Export lin3e614_run.
Local Open Scope nat_scope.
Lemma free_steps o n m : roomAtO o n (m-1) ->
 flatVisits (upperP (level n)) (atDateO o (level n)) m (freeAtO o n).
Proof.
 intros Room R. apply ascent_steps. intros j z c w J Start Up.
 exact (free_stepO o n R j z w c (earlier_roomO o n j (m-1) ltac:(lia) Room) Start Up).
Qed.
End lin3h07_free.

Module lin3e235_price.
Import lin3t_round lin3b1_jump lin3r20_round lin3e190_merge lin3e38_lvk lin3e213_train lin3e34_tr lin3e233_train lin3e233_mark lin3e233_middle lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem returned_large q p I b B a :
 let z:=z3 q p in let f:=(3+z)%nat in
 scales3 q p -> middle q I -> Z.of_nat b<=Z.of_nat B+p4 p ->
 Z.of_N a=5+Z.of_nat B+(-32*train3 p I-48+128*p4 z-Z.of_nat b)+
    lin3e190_merge.bias f ->
 p4 f<=4*Z.of_N (a-2).
Proof.
 intros z f H M D E.
 pose proof (proj2 (proj2 (train3_range _ _ _ H M))) as R. fold z in R.
 pose proof (proj2 (end3_price _ _ H)) as K. fold z in K.
 assert (F:5<=Z.of_nat z) by (unfold z,z3;destruct H;lia).
 pose proof (lin3e38_lvk.p4_lin z ltac:(lia)) as L. rewrite <-p4_eq in L.
 assert (Y:p4 f=64*p4 z).
 { change (p4 (S (S (S z)))=64*p4 z). rewrite !fourS. lia. }
 unfold lin3e190_merge.bias in E. lia.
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
 (Z.of_nat (B+olen1 (lastObj p (paid4 p)))<=p4 p+p4 (z3 q p))%Z.
Proof.
 intros (A & J) Bound.
 pose proof (mass_formula (S (S p))) as C. unfold trainMass in C.
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (p4_lin q ltac:(lia)) as M. rewrite <-p4_eq in M.
 pose proof (compare_p4 (S (S (S (S q)))) (z3 q p) ltac:(unfold z3;lia)) as D.
 rewrite !fourS in D. pose proof (paid4_eq p).
 unfold lastObj. cbn [olen1]. rewrite Nat2N.id. lia.
Qed.
Lemma amount5_bound q p b B :
 scales3 q p -> (Z.of_nat B<=8*p4 q)%Z ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 (Z.of_nat (amount5 p b B)<=p4 (size5 q p))%Z.
Proof.
 intros A C T. pose proof (last_mass q p B A C). pose proof (paid4_eq p).
 unfold amount5,size5. pose proof (four_pos (z3 q p)).
 change (3+z3 q p) with (S (S (S (z3 q p)))). rewrite !fourS. lia.
Qed.
Lemma exit_price q p I B :
 scales3 q p -> lin3e233_middle.middle q I -> (Z.of_nat B<=8*p4 q)%Z ->
 strongPrice (S (z3 q p)) (Z.to_nat (exitToken q p I B)).
Proof.
 intros H M U.
 pose proof (last_mass q p B H U) as O.
 destruct (train3_range _ _ _ H M) as (_ & L & T).
 pose proof (proj2 (end3_price _ _ H)) as K.
 pose proof (lin3e38_lvk.p4_lin (z3 q p) ltac:(unfold z3;destruct H;lia)) as D. rewrite <-p4_eq in D.
 unfold strongPrice,exitToken,lin3e190_merge.bias. rewrite !fourS. unfold z3 in *. lia.
Qed.

Theorem exit_stepT n Q d ds row t c p b r :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let q:=child_size (d::ds) in let f:=3+z3 q p in
 let tok:=tokT (d::ds) (row::t) rr p in let g:=gapT (d::ds) (row::t) rr p b in
 dP d=upperP ka -> scales3 q p -> (32*p4 f<=Z.of_nat b)%Z ->
 roomAtO true n Q -> shortPath d ds row t rr ->
 irrFar n true (S (S p)) b r Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, c -[tm]->* dst /\
 irrFar n false f g r (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (Z.to_N tok)) []) dst /\
 g<=b /\ (Z.of_nat b-16*p4 f<=Z.of_nat g)%Z.
Proof.
 intros ka rr q f tok g E Sc High Room H (F & R & Far & Free).
 pose proof (four_pos f) as Pos.
 assert (Paid:paid4 p<=b).
 { pose proof (paid4_eq p). pose proof (compare_p4 p f ltac:(unfold f,z3;lia)). lia. }
 destruct (paid_stop n R Q d ds row t c p b r E Sc Paid Room H Far Free)
   as (Mid & Bound & Bs & src & (W & Z & u & Rep & Mass & ->) & Shift).
 destruct (down_any q p _ b W Z u Sc Mid Paid ltac:(fold f;lia) Rep (freeLeftT n Q) Bs r)
   as (a & Two & Remainder & Cost & Run).
 assert (Eq:Z.of_N a=tok).
 { rewrite Cost. unfold tok,tokT,exitToken,signal5,full. fold ka rr q in Mass |- *.
   cbn [clS after3] in Mass. pose proof (paid4_eq p) as U. clear - Paid Mass U. lia. }
 assert (Tail:Fin (WOv f *> [S0]^^g *> r)) by (apply Fin_app;apply Fin_pow;exact F).
 destruct Tail as (T & Rear).
 assert (Exit:exitForm (ls (freeLeftT n Q) (btoks Bs)) (N.to_nat (a-2)) (den T 0inf)
      (overflow3 (freeLeftT n Q) Bs f a g r)).
 { rewrite <-Rear,N2Nat.inj_sub. apply plain_exit. lia. }
 destruct (Shift T a _ Two Run Exit) as (dst & Path & Next).
 rewrite <-Eq,N2Z.id. exists dst. split;[exact (progress_evstep _ _ _ Path)|].
 split;[exact (conj F (ex_intro _ T (conj Rear Next)))|].
 change (Z.of_nat b-8*p4 f<=Z.of_nat g<=Z.of_nat b)%Z in Remainder.
 clear - Pos Remainder. split;lia.
Qed.
End lin3h12_token.

Module lin3h13_start.
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e233_train lin3e242_limit lin3e213_train lin3h09_frozen lin3h09_side lin3h10_route
 lin3h07_free lin3h05_origin lin3h12_route lin3e93_sweep lin3h12_token lin3e532_budget lin3e203_ret.
Local Open Scope nat_scope.
Local Opaque roomAtO.
(* Both lines use the same reserve. At height e it pays up to
   64 times 4^e, more than either fee can cost. *)
Lemma power_unit e : power e=(64*p4 e)%Z.
Proof. unfold power. rewrite <-p4_eq,lin3e214_end.p4plus. change (p4 3) with 64%Z. lia. Qed.
Lemma line_spend res s e g :
 s<e -> e+3<=res -> creditAt res s g ->
 (32*p4 e<=Z.of_nat g)%Z /\
 forall h,(Z.of_nat g-16*p4 e<=Z.of_nat h)%Z -> creditAt res e h.
Proof.
 intros L Cap C. pose proof (spend res s e g L Cap C) as [Paid Back].
 rewrite power_unit in Paid,Back. pose proof (four_pos e).
 split;[lia|intros h B;apply Back;lia].
Qed.
Theorem stepY n tail res Q a s g z a1 s1 z1 c :
 let ka:=level n in
 roomAtO true n Q -> s1+3<=res -> creditAt res s g ->
 routeAtD (upperP ka) (lineT ka Q) a s z a1 s1 z1 ->
 irrFar n a s g tail Q z c ->
 exists g1 dst, c -[tm]->* dst /\ irrFar n a1 s1 g1 tail (S Q) z1 dst /\
  g1<=g /\ creditAt res s1 g1.
Proof.
 intros ka Room Cap Cr V Far.
 destruct V as [death s z w U|d ds row ss p va vb j e E H Sc|ds ss C x v p Dr Sc].
 - destruct Far as (F & R & Side & Free).
   destruct (lin3e525_relay.free_stepO true n R Q z w c Room Free U) as (dst & Run & A).
   exists g,dst. split;[exact (progress_evstep _ _ _ Run)|].
   exact (conj (conj F (ex_intro _ R (conj Side A))) (conj (le_n _) Cr)).
 - destruct (line_spend _ _ _ _ (lin3e540_visit.short_grows j p) Cap Cr) as [Pay Back].
   assert (Ep:p=S (S (p-2))) by (destruct Sc;lia). rewrite Ep in Far.
   destruct (exit_stepT n Q d ds row ss c (p-2) g tail E Sc Pay Room H Far)
     as (dst & Run & Step & Le & Gap).
   eexists. exists dst. exact (conj Run (conj Step (conj Le (Back _ Gap)))).
 - assert (L:S p<finalSize (lin3e20_zone.PEof C) p) by (unfold finalSize;lia).
   destruct (line_spend _ _ _ _ L Cap Cr) as [Pay Back].
   destruct (frozen_stepT n Q ds ss C x v c p g tail Room Sc Pay Dr Far)
     as (_ & dst & Run & Step & Le & Gap).
   eexists. exists dst. exact (conj Run (conj Step (conj Le (Back _ Gap)))).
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
 (Z.of_N a=5+Z.of_nat B+signal5 q p I (paid4 p)+lin3e190_merge.bias f)%Z ->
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
 unfold signal5,lin3e190_merge.bias in Eq. fold z in Low,High,Eq. lia.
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
 pose proof (proj1 (lin3h09_down.return_cost _ _ _ A M)) as Cost.
 destruct (blank_return f (signal5 q p I (paid4 p)) W Z
   ltac:(unfold f,sizeD;lia) R ltac:(unfold f,sizeD;lia) l v)
   as (a & Two & Eq & Run).
 exists a. split;[exact Two|]. split.
 - refine (returned_large q p I (paid4 p) _ _ A M _ Eq). pose proof (paid4_eq p). lia.
 - split;[exact (last_charge q p I _ _ A M Bound Eq)|exact Run].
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
 pose proof (lin3f79_base.vobj_ok _ _ _ (end3 q p I (paid4 p) A M Paid)) as Step.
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
Theorem read_exit o n Q d ds row ss Rt c (Band:nat->Prop) rear :
 let k:=level n in let r:=atDateO o k Q in let q:=child_size (d::ds) in
 let I:=leafReading (d::ds) (row::ss) r in let B:=leafMass (d::ds) (row::ss) r in
 roomAtO o n Q -> dP d=upperP k -> shortPath d ds row ss r ->
 freeAtO o n Rt Q (zoneT (d::ds) (row::ss) []) c ->
 (forall l src, lin3e233_middle.middle q I -> (Z.of_nat B<=8*p4 q)%Z ->
    holding (firstOdd q I) B l (den Rt 0inf) src ->
    Fin rear /\ exists v dst, Band v /\ src -[tm]->+ dst /\ exitForm l v rear dst) ->
 exists R v dst, rear=den R 0inf /\ Band v /\ c -[tm]->+ dst /\
 freeAtO o n R (S Q) (zoneT (d::ds) (cleared (d::ds) (row::ss) r (N.of_nat (v+2))) []) dst.
Proof.
 intros k r q I B Room E Short Free Pay.
 pose proof (mass_short k 1 _ _ _ _ _ ltac:(unfold k,level;lia) E Short) as Cap.
 destruct (path_stopO o n Rt Q d ds row ss c E Short Free)
   as (src & Walk & u & x & Carry & Bs & Ge & (Mid & Hold) & Gap).
 destruct (Pay _ _ Mid Cap Hold) as ((R & Tail) & v & out & Paid & Run & Exit).
 rewrite Tail in Exit.
 destruct (shift_exit o n Q u x Bs v R _ out Room Carry Ge Exit (Gap v R (upperP k)))
   as (dst & Move & End).
 exists R,v,dst. split;[exact Tail|]. split;[exact Paid|]. split;[|exact End].
 exact (progress_trans _ _ _ _ Walk (progress_trans _ _ _ _ Run Move)).
Qed.
End Far.
End lin3e626_direct.

Module lin3e636_base.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e42_fast lin3e221_loop lin3e549_bounds lin3e565_seed
 lin3e570_row lin3e570_ready lin3e570_chain lin3e583_block lin3e583_pass
 lin3h05_origin lin3h50_lift lin3h52_root lin3e540_visit.
Export lin3e636_ports.
Local Open Scope nat_scope.
(* A caller accepts ordinary visits and open requests. In an open
   request it chooses the actual token and the new suffix together. *)
Record deal := Deal { width:nat; price:N->Prop; rear:list run->Prop }.
Definition issue P (f:nat->Z) D (X:site) (B:visitState) j z :=
 forall wf c,exitTok P (f j) (width D) z wf -> X j z c ->
 exists a R dst,price D a /\ rear D R /\ c -[tm]->+ dst /\ B R (S j) (wf a) dst.
Definition canPay P f m D X B := forall j z,j<m -> issue P f D X B j z.
(* The first payment ends the charged visits. The next visits have
   height zero and preserve the suffix until the last payment. *)
Definition serves F P f m E D L A B :=
 canStep F P f m E A /\ canPay P f m D (A true E) B /\
 flatVisits P f m B /\
 (forall R,rear D R -> canPay P f m L (B R) B).

Lemma run_plan {F P f m E A} (Step:canStep F P f m E A) {i q a p z b e w c} :
 rowPlan F P f i q a p z b e w -> A a p i z c -> i+q<=m -> e<=E ->
 exists dst,c -[tm]->* dst /\ A b e (i+q) w dst.
Proof.
 revert i a p z c. induction q as [|q IH];intros i a p z c T Start Bound Cap.
 - destruct T as (-> & -> & ->). rewrite Nat.add_0_r. exists c. exact (conj (evstep_refl _ _) Start).
 - destruct T as (d & h & t & One & More).
   pose proof (lin3e560_request.route_steps _ _ _ _ _ _ _ _ _ _ _ More) as H.
   destruct (Step i a p z d h t c ltac:(lia) ltac:(lia) One Start) as (mid & Move & Next).
   replace (i+S q) with (S i+q) in Bound |- * by lia.
   destruct (IH _ _ _ _ _ More Next Bound Cap) as (dst & Rest & Done).
   exists dst. exact (conj (evstep_trans _ _ _ _ Move Rest) Done).
Qed.

Definition atCall o n (X:site) : site :=
 fun j z => X (callDate j) (@rowD o (level n) (2*S j+2) z).
Definition callState o n : visitState := fun R=>atCall o n (freeAtO o n R).
Definition above d r (X:site) : site :=
 fun j t c => exists z,overRow d r j z t /\ X (thirdDate j) z c.

Definition overV (A:visitState) d r : visitState := fun R=>above d r (A R).

Section Parent.
Variables (d:ldat) (r:Z) (m:nat).
Local Notation P := (dP d).
Local Notation f := (rowIn d r).
Local Notation C := (Pnx P).
Local Notation g := (childClock d r).
Hypotheses (Reg:RegA P) (Fund:forall i,i<=m -> routePaid d r i).
Lemma parent_steps F E A : canStep F P f (thirdDate m) E A ->
 canStep F C g m E (fun a p=>above d r (A a p)).
Proof.
 intros Step j a p t b e v c J Cap One (z & Saved & Start).
 destruct (frame_parent F d r j z a p t Reg (fun i H=>Fund i ltac:(lia)) Saved)
   as (w & out & Three & Pass & Next).
 destruct (run_plan Step Three Start ltac:(unfold thirdDate;lia)
   (Nat.le_trans _ _ _ (route_order _ _ _ _ _ _ _ _ _ One) Cap)) as (mid & Run & Paid).
 destruct (Step (thirdDate j+3) _ _ _ _ _ _ _ ltac:(unfold thirdDate;lia) Cap
   (lin3e582_flow.transfer_route Pass One) Paid) as (dst & Move & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run Move)|].
 exists (out v). split;[apply Next|].
 replace (thirdDate (S j)) with (S (thirdDate j+3)) by (unfold thirdDate;lia). exact End.
Qed.

(* The caller prepares for three visits, then pays on the fourth.
   Its frame works for whichever token the payment supplies. *)
Lemma parent_issue F E A D B : canStep F P f (thirdDate m) E A ->
 canPay P f (thirdDate m) D (A true E) B ->
 canPay C g m D (above d r (A true E)) (overV B d r).
Proof.
 intros Step Pay j t J wf c Tok (z & Saved & Start).
 destruct (frame_parent F d r j z true E t Reg (fun i H=>Fund i ltac:(lia)) Saved)
   as (w & out & Three & Pass & Next).
 destruct (run_plan Step Three Start ltac:(unfold thirdDate;lia) (le_n _)) as (mid & Run & Paid).
 destruct (Pay (thirdDate j+3) w ltac:(unfold thirdDate;lia) _ _ (carry_exit Pass Tok) Paid)
   as (a & R & dst & Price & Rear & Move & End).
 exists a,R,dst. split;[exact Price|]. split;[exact Rear|]. split.
 - exact (evstep_progress_trans _ _ _ _ Run Move).
 - exists (out (wf a)). split;[apply Next|].
   replace (thirdDate (S j)) with (S (thirdDate j+3)) by (unfold thirdDate;lia). exact End.
Qed.

Theorem parent_service F E D L A B :
 serves F P f (thirdDate m) E D L A B ->
 serves F C g m E D L (fun a p=>above d r (A a p)) (overV B d r).
Proof.
 intros (Step & Pay & Flat & Last).
 split;[exact (parent_steps _ _ _ Step)|]. split;[exact (parent_issue _ _ _ _ _ Step Pay)|].
 split;[intro R;exact (parent_steps _ _ _ (Flat R))|].
 intros R Tail. exact (parent_issue _ _ _ _ _ (Flat R) (Last R Tail)).
Qed.
End Parent.
End lin3e636_base.

Module lin3e615_cross.
Import Individual62 lin3r_rules lin3e476_step lin3e41_tow lin3e233_mark lin3e366_train lin3e233_train lin3e526_stop lin3e279_rows lin3e529_join lin3e582_flow.
Local Open Scope nat_scope.
Local Opaque zoneT.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma drop_height a b : sizeD a b-3=z3 a b.
Proof. unfold sizeD. lia. Qed.
End Far.
End lin3e615_cross.

Module lin3e673_free.
Import lin3e221_loop lin3r_rules lin3e223_place lin3e525_bridge lin3e525_relay lin3e610_shift lin3e672_lean lin3e227_relay lin3h05_origin
 lin3h07_shift lin3e540_touch.
Local Open Scope nat_scope.
Local Opaque upperP freeAtO.
Theorem walk_budgetO o n R Q z c T post :
 let k:=level n in
 first_dateO o k<=Q -> budgetO o n Q -> freeAtO o n R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n T (S Q) post dst.
Proof.
 intros k L Budget H W.
 pose proof (next_gates o n R Q z c L H) as Next.
 apply (walk_shift o n R Q z c T post H W). intros s x Bs ts r C G V Gap.
 exact (shift_budgetO o n Q s x Bs ts r T post (or_intror (conj Budget Next)) C G V Gap).
Qed.
Theorem free_walkO o n R Q z c T post :
 let k:=level n in
 roomAtO o n Q -> freeAtO o n R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n T (S Q) post dst.
Proof.
 intros k Room H W. apply (walk_shift o n R Q z c T post H W). intros s x Bs ts r C G V Gap.
 exact (shift_roomO o n Q s x Bs ts r T post Room C G V Gap).
Qed.
Theorem free_walk n R Q z c T post :
 let k:=level n in
 roomAt n Q -> freeAt n R Q z c ->
 walks (upperP k) (atDate k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAt n T (S Q) post dst.
Proof. intros k Room. exact (free_walkO false n R Q z c T post Room). Qed.
End lin3e673_free.

Module lin3e674_root.
Import lin3e20_zone lin3e223_place lin3e255_tick lin3e558_action lin3e672_lean lin3e673_carry
 lin3h15_e504_hist lin3h17_e546_gate lin3h18_cycle lin3h52_root.
Local Open Scope nat_scope.
(* The same carry returns through either root, including a change
   of suffix. The quiet turns after the carry depend on the deadline. *)
Theorem walk_root o k D t R T w :
 4<=k -> D mod 2=0 -> @rootLimit o k (2*D+3) ->
 walks (Pnx (upperP k)) (@amtD o k D) t R w T ->
 walks (upperP k) (@due o k (2*D+3)) (@rowD o k D t) R (@restart o k D w) T.
Proof.
 intros K E L V. exact (parent_walk (@call_data o k D t K E L) V).
Qed.
End lin3e674_root.

Module lin3e681_scale.
Import Individual62 lin3e20_zone lin3e35_kap lin3e38_lvl lin3e476_step.
Local Open Scope nat_scope.
Lemma show_PL k i : PL k (S i)=Pnx (PL k i).
Proof. reflexivity. Qed.
End lin3e681_scale.

Module lin3e684_depth.
Import Individual62 lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e476_step lin3e514_deficit
 lin3e584_plan lin3e584_row lin3e521_scale lin3e233_train lin3e366_train lin3e371_end.
Local Open Scope nat_scope.
Local Opaque P0K.
Lemma successive_height P p :
 dvHeight P p=p+6*P+17.
Proof. unfold dvHeight,dbHeight,endHeight,sizeD,z3,Pnx,PEof. lia. Qed.
(* Width grows by 3P+8 and height by 6P+17. Height minus twice
   the width therefore gains one at each step, from the very first. *)
Lemma height_line k j :
 ordinaryHeight k j+3*P0K k+1=2*PL k (S (S j))+j.
Proof.
 induction j as [|j IH].
 - change (jump_at k+3*P0K k+1=2*upstairs k+0).
   pose proof (exponent_distance k). unfold PEof in H. lia.
 - change (dvHeight (PL k (S (S j))) (ordinaryHeight k j)+3*P0K k+1=2*Pnx (PL k (S (S j)))+S j).
   rewrite successive_height. unfold Pnx. lia.
Qed.
Lemma price_at k z : dP (profile k z)=PL k (4+z).
Proof. reflexivity. Qed.
Lemma altitude_line k z :
 altitude k z+3*P0K k=2*PL k (4+z)+z+1.
Proof.
 pose proof (height_line k (S (S z))) as H.
 change (altitude k z+3*P0K k+1=2*PL k (4+z)+S (S z)) in H. lia.
Qed.
End lin3e684_depth.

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
 Fin r /\ exists v dst, exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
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
 lin3e359_return lin3c3_marker lin3e91_chain lin3e401_scale lin3e233_train lin3e526_stop lin3e525_relay lin3e525_bridge lin3e279_rows lin3b2_rle lin3e583_four
 lin3e529_join lin3e626_direct lin3e621_exit lin3i14_e621_exit lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e41_tow.zoneT lin3e612_all.exitRear level.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem cross_closed n bare j Q p b c d ds row ss R0 :
 let k:=level n in let r:=atDate k Q in
 let e:=sizeD (child_size (d::ds)) (p-2) in let Rt:=right_at bare j in
 let w:=fun a=>zoneT (d::ds) (lin3e281_clear.cleared (d::ds) (row::ss) r a) [] in
 roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (power p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) (p-2)))%Z ->
 dP d=upperP k -> shortPath d ds row ss r -> scales3 (child_size (d::ds)) (p-2) ->
 mk6 *> trainE p b Rt=den R0 0inf ->
 freeAt n R0 Q (zoneT (d::ds) (row::ss) []) c ->
 exists R v last,snd (lin3e612_all.exitRear bare j e (b mod 4))=den R 0inf /\
 exitBand j e v /\ c -[tm]->+ last /\
 freeAt n R (S Q) (w (paidToken v)) last.
Proof.
 intros k r e Rt w Room Min Size (Funds & Top) D Short Scale Eq Free.
 destruct (read_exit false n Q d ds row ss R0 c (exitBand j e)
          (snd (lin3e612_all.exitRear bare j e (b mod 4))) Room D Short Free)
   as (R & v & dst & Tail & Price & Run & End).
 2: { exists R,v,dst.
      exact (conj Tail (conj Price (conj Run End))). }
 intros l src Mid Cap Hold. rewrite <-Eq in Hold.
 destruct (odd_cross _ _ _ _ _ _ _ _ Scale Funds Mid Hold) as (mid & Walk & Drop).
 destruct (lin3i14_e621_exit.all_payments bare j _ p b mid l _ _ Min Scale Size Top
    (conj Cap (conj Mid Drop))) as (FinR & v & dst & Paid & Run & Exit).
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
 rewrite (lin3e105_model.Yq_shift ka i (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) in C.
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
 (3*p4 (upperP ka)<=Z.of_N g+2)%Z -> exactRoom ka i t g /\
 (p4 (P0K ka)<=Z.of_N (Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12)))%Z.
Proof.
 intros K T E P G. unfold exactRoom.
 pose proof (refused_token ka i t K T E P) as C. rewrite cap_small in C.
 pose proof (lin3e216_room.compare_p4 (PK ka+4) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
 replace (PK ka+4) with (S (S (S (S (PK ka))))) in U by lia. rewrite !lin3e213_train.fourS in U.
 pose proof (lin3e216_room.compare_p4 (P0K ka) (upperP ka) ltac:(unfold upperP,Pnx,PK;lia)) as W.
 pose proof (lin3e213_train.four_pos (PK ka)) as F. split;[lia|]. rewrite Z2N.id by lia. lia.
Qed.
Local Opaque upperP.
End lin3x75_room.
