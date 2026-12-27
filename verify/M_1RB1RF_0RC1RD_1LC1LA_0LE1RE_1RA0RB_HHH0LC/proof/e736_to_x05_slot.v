(* 15 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e232_to_e493_land
 e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e26_to_e485_digits e27_to_e28_merge e289_to_f80_f31_ten e30_to_e40_chk
 e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots
 e491_to_e706_join e499_to_e512_hit e51_to_e111_item e51_to_e93_frz e547_to_h17_limit e565_to_exv_law e585_to_e684_depth e586_to_e762_edge
 e644_to_e648_wide e645_to_e665_all e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e687_to_x04_spent
 e708_to_x04_series e713_to_e722_cap e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape e735_band_to_full e735_to_xv5_poly
 e74_to_e196_spill e84_to_e714_step f14_to_v16_word f17_to_h93_rows m1_to_m2_reent.
From L3 Require lin3e763_facts.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e736_profile.
Import lin3r_rules lin3e20_zone lin3e714_train lin3e38_lvl lin3e41_tow lin3e725_tag lin3e727_object lin3e729_row lin3e735_plain lin3e735_full
 lin3e735_read lin3e584_row lin3e653_find lin3e648_wide lin3e648_rules lin3e644_row lin3e591_orbit.
Local Opaque lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend lin3e257_div.token lin3e271_full.train_cost lin3e554_source.initialUpper
 lin3e653_start.horizonX lin3e671_law.rootDate lin3e93_sweep.vtrain lin3e566_law.thirdValue lin3e653_start.horizonY lin3e565_tail.thirdLength
 lin3e111_marg.BQ lin3e570_row.rowPrice lin3e729_slots.oldSlots lin3e573_order.valueAt lin3e93_sweep.p4 profile lin3e570_row.rowFund.
Lemma profile_plain k z a r B :
 6<=k -> z<=k -> rowFacts k z r a B -> (z=0 -> B=adjustment z) ->
 plainRow (profile k z) r.
Proof.
 intros K Z0 F E. destruct (profiles k z K Z0) as (D & R & _).
 pose proof (proj1 (proj2 (profile_rules k z a r B 5 K Z0 F E))) as Pos.
 pose proof (proj2 (proj2 (proj1 F))) as Low.
 split;[exact (conj D (conj (proj1 R) (conj Pos Low)))|].
 split;[|exact (tier_residue k (S (rowIndex z)) K)].
 change (Pnx (PL k (S (rowIndex z))) mod 4=0).
 apply Nat.mod_divide;[lia|]. exists (PL k (S (rowIndex z))+2). unfold Pnx. lia.
Qed.
End lin3e736_profile.

Module lin3f59_rows.
Import List lin3e565_tail lin3e41_tow lin3e42_fast lin3e38_lvl lin3f27_fold lin3e584_plan lin3e570_row lin3e695_drop lin3e729_caller lin3e725_tag
 lin3e653_start lin3e653_find lin3e695_line lin3f34_rows lin3e736_profile lin3e648_rules lin3e648_initial lin3e763_facts lin3e644_row lin3e584_row
 lin3e762_edge lin3e267_class lin3e591_orbit lin3e765_back.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e699_guard.lastTurn
 lin3e671_law.rootDate lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk
 lin3e93_sweep.vend lin3e659_bound.wideMarker lin3e573_order.valueAt rowPrice lin3e227_upper.tollL rowFund returnFields lin3f27_link.rowGrow
 lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt.
Definition basicRow (w:rowD) : Prop :=
 let '(d,r,u,m,v):=w in
 v=returnFields d r u /\ RegA (dP d) /\ plainRow d r /\ (4*dM d<=4^Z.of_nat (dP d))%Z /\
 linedUp d /\ forall i,i<u -> rowFund d r i.
Lemma profile_money k z : (4*dM (profile k z)<=4^Z.of_nat (dP (profile k z)))%Z.
Proof.
 unfold profile,descriptor. cbn [dM dP].
 set (P:=PL k (S (S (rowIndex z)))).
 pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
Qed.
Lemma facts_basic k z a B m :
 6<=k -> z<=k -> rowFacts k z (amount k z) a B -> (z=0 -> B=adjustment z) ->
 basicRow (rowOf (profile k z) (amount k z) (limitAt (profile k z) (amount k z) m) m).
Proof.
 intros K Z0 F E. unfold rowOf,basicRow.
 split;[reflexivity|]. split;[exact (proj1 (both_regular k z K))|].
 split;[exact (profile_plain k z a _ B K Z0 F E)|]. split;[exact (profile_money k z)|].
 split;[exact (profiles_lined k z K Z0)|].
 intros i I.
 destruct (profile_rules k z a _ B 5 K Z0 F E) as (_ & _ & Fund & _).
 exact (Fund i (proj2 (proj2 (limit_spec (profile k z) (amount k z) m)) i I)).
Qed.
Theorem profile_basic k z m :
 6<=k -> z+6<=k -> basicRow (rowOf (profile k z) (amount k z) (limitAt (profile k z) (amount k z) m) m).
Proof.
 intros K Z0. destruct z as [|z].
 - exact (facts_basic k 0 (k-6) (adjustment 0) m K ltac:(lia) (fourth_facts6 k (k-6) ltac:(lia)) (fun _=>eq_refl)).
 - refine (facts_basic k (S z) (k-S z-6) (adjustment (S z)) m K ltac:(lia)
     (generated_facts k (S z) (k-S z-6) ltac:(lia) ltac:(lia)) _). intro H. discriminate H.
Qed.
Theorem origin_basic k z :
 6<=k -> z+7<=k ->
 let d:=profile k (S z) in let D:=dP d in
 plainRow d (originR k z) /\ (4*dM d<=4^Z.of_nat D)%Z /\ 128<=D /\ RegA D /\ linedUp d.
Proof.
 intros K Z0 d D.
 destruct (profile_basic k (S z) 0 K ltac:(lia)) as (_ & R & A & M & L & _).
 pose proof (proj1 (proj1 R)).
 refine (conj A (conj M (conj _ (conj R L)))). unfold D,d. lia.
Qed.
End lin3f59_rows.

Module lin3h100_zone.
Import lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e51_sweepv lin3e111_int lin3e111_marg lin3e123_tg lin3e525_tick lin3e707_train
 lin3e714_reserve lin3e714_step lin3e714_train lin3e105_skel lin3f10_guard lin3e707_cost lin3f27_link lin3b1_jump lin3e51_wakef lin3e131_foldw
 lin3e136_foldv lin3e731_render lin3f14_frozen lin3f23_read lin3e93_sweep.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ
 lin3e107_sweep.vfrzX vmk vend.
Lemma p4_le a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Definition between P T (g:N) := (p4 P<=Z.of_N g<=64*p4 T)%Z.
Lemma wide_marker r T P j h q b s g :
 (1<=r)%Z -> 128<=P -> P<=T -> 64<=q<=limit P -> j<>KV ->
 margin r (p4 T) j h q b s -> between P T g ->
 exists d,vmk s g=Some d /\ margin r (p4 T) j h (S q) (rN g) d.
Proof.
 intros R L LT (Q & C) J H (A & B).
 pose proof (big_price _ L) as B0. pose proof (small_cost P q L C) as S0. pose proof (p4_le P T LT) as M.
 apply bank_marker with (b:=b);try assumption;try lia.
 unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];(clear - A B0 S0;lia).
Qed.
Lemma wide_train r T P j h gs :
 (1<=r)%Z -> 128<=P -> P<=T -> j<>KV -> Forall (between P T) gs ->
 forall q b s,64<=q -> q+length gs<=limit P -> margin r (p4 T) j h q b s ->
 exists d b',vtrain s gs=Some d /\ margin r (p4 T) j h (q+length gs) b' d.
Proof.
 intros R L LT J G. induction G as [|g gs X H IH];intros q b s Q U F;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s,b. split;[reflexivity|exact F].
 - destruct (wide_marker r T P j h q b s g R L LT ltac:(lia) J F X) as (a & E & V).
   destruct (IH (S q) (rN g) a ltac:(lia) ltac:(lia) V) as (d & b' & E2 & V2).
   exists d,b'. cbn [vtrain]. rewrite E. split;[exact E2|].
   replace (q+S (length gs)) with (S q+length gs) by lia. exact V2.
Qed.
Lemma six_between P T : 128<=P -> P<=T -> between P T (sixGap P).
Proof.
 intros L LT. pose proof (p4_le P T LT) as M. unfold between,sixGap.
 pose proof (proj2 (six_bound P P (le_n _))) as U.
 rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
 rewrite N2Z.inj_mul,LpF_eq in U. change (Z.of_N 6) with 6%Z in U.
 pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
 pose proof (big_price P L). lia.
Qed.
Lemma wide_six r T P j h q b s :
 (1<=r)%Z -> 128<=P -> P<=T -> j<>KV -> 64<=q -> q+P+1<=limit P ->
 margin r (p4 T) j h q b s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ margin r (p4 T) j h (q+P+1) 2 d.
Proof.
 intros R L LT J Q U H.
 destruct (wide_marker r T P j h q b s _ R L LT ltac:(lia) J H (six_between P T L LT)) as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. fold (sixGap P) in E.
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 pose proof (limit_mono P T LT) as LM.
 exact (scale_six r T j h P R ltac:(lia) J LT (S q) a ltac:(lia) ltac:(lia) V).
Qed.
Lemma wide_frozen r X q p s g c :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> (c=1 \/ c=3) -> margin r X KE 1 q c s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\ margin r X KE 0 (S q) 0 a.
Proof.
 intros R0 X1 Q A B Chk [->| ->] H.
 - exact (frozen_one r X 1 q p s g R0 X1 Q A B Chk H).
 - exact (frozen_e r X 1 q p s g R0 X1 Q A B Chk H).
Qed.
Lemma staged_pair r P q b s y g :
 let p:=2*P+3 in
 rOK r -> rOK (r+2) -> 128<=P -> Z.to_nat (r-536870912)+(P+40)<=q -> q+3*P+12<=limit P ->
 between P (2*P+6) y -> (rN y=1 \/ rN y=3) -> bchk p g=true -> between P (Pnx P) (g-bneed p) ->
 margin r (p4 P) K1 0 q b s ->
 exists a e,vobj s (OA (sixGap P::dtsN P) y)=Some a /\ vitemV a (Bword P g)=Some e /\
  margin (r+2) (p4 (Pnx P)) K1 0 (q+3*P+9) (rN (g-bneed p)) e.
Proof.
 intros p R0 R2 L Q U (Ya & Yb) Yr Chk (Wa & Wb) H.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 assert (R1':(1<=r)%Z) by (unfold rOK in R0;lia).
 set (M:=2*P+6).
 destruct (wide_six r P P K1 0 q b s R1' L (le_n _) ltac:(discriminate) ltac:(lia) ltac:(lia) H) as (a & Tr & Va).
 pose proof (lift_any r (p4 P) M K1 0 (q+P+1) 2 a R0 (p4_nonneg P) ltac:(unfold M;lia) Va) as Va1.
 pose proof (limit_mono P M ltac:(unfold M;lia)) as LM.
 pose proof (small_cost P (q+P+1) L ltac:(unfold limit in U;lia)) as S0.
 pose proof (p4_le P M ltac:(unfold M;lia)) as M0. pose proof (big_price P L) as B0.
 destruct (bank_end (r+1) (p4 M) K1 0 (q+P+1) a y KE 1 (2+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) Va1 ltac:(lia) Yb eq_refl) as (d & O & F).
 assert (L1:limit P<=limit (2*P+1)) by (apply limit_mono;lia).
 destruct (upper_room P (2+(q+P+1)) L ltac:(lia)) as (Rm & Sc & _). fold p in Rm,Sc.
 pose proof (p4_le (2*P+4) M ltac:(unfold M;lia)) as M4.
 pose proof (big_price M ltac:(unfold M;lia)) as X1.
 destruct (wide_frozen (r+1) (p4 M) (2+(q+P+1)) p d g (rN y) R1 X1 ltac:(lia) Rm ltac:(lia) Chk Yr F)
   as (a2 & Eq & Pw' & Bw & Next).
 destruct (units_from (r+1) M 0 (S (2+(q+P+1))) 0 a2 p R1 ltac:(unfold M;(clear - L;lia)) ltac:(unfold p,M;(clear - L;lia)) ltac:(clear - L Q;lia)
   ltac:(unfold p;(clear - B0 LM M U Wa p;lia)) ltac:(left;reflexivity) Next) as (d2 & V & Last).
 pose proof (lift_any (r+1) (p4 M) (Pnx P) KE 0 (S (2+(q+P+1))+p) 2 d2 R1 ltac:(lia)
   ltac:(unfold Pnx,p;lia) Last) as Last2.
 replace (r+1+1)%Z with (r+2)%Z in Last2 by (clear;lia).
 pose proof (small_cost P (S (2+(q+P+1))+p) L ltac:(unfold limit in U;unfold p;lia)) as S1.
 destruct (end_false (r+2)%Z (p4 (Pnx P)) 0 (S (2+(q+P+1))+p) d2 (g-bneed p)%N R2
   (big_price (Pnx P) ltac:(unfold Pnx;(clear - L;lia))) ltac:(clear - L Q p;lia) ltac:(clear - B0 S1 Wa Wb p;lia) Last2) as (e & O2 & End).
 exists d,e. split;[cbn [vobj];rewrite Tr;exact O|]. split.
 - cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O2.
 - replace (q+3*P+9) with (S (2+(q+P+1))+p+2) by (unfold p;lia). exact End.
Qed.
Lemma trailRuns_cat a : forall b R,trailRuns (a++b) R=trailRuns a (trailRuns b R).
Proof. induction a as [|g a IH];intros b R;[reflexivity|]. cbn [app trailRuns]. rewrite IH. reflexivity. Qed.
End lin3h100_zone.

Module lin3h100_tail.
Import lin3e0_fastphi lin3e20_zone lin3e35_hcr lin3e123_chk lin3e714_train lin3e715_saved lin3e105_skel lin3e723_intro lin3e723_word lin3b1_jump
 lin3e42_fast lin3e51_vbf lin3e51_wakef lin3f23_bottom lin3e722_gap lin3h100_zone lin3e93_sweep.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Lemma tagged_between P g : taggedGap P g -> between P P g.
Proof. intros (R & _). exact R. Qed.
Lemma word_between P g :
 let p:=2*P+3 in
 RegA P -> 128<=P -> priceB P g ->
 bchk p g=true /\ between P (Pnx P) (g-bneed p) /\ (residueB P g=3 -> rN (g-bneed p)=3).
Proof.
 intros p R L Pr.
 destruct (square_scale P) as (S1 & S4 & S3).
 pose proof (paid_space P L) as Sp. pose proof (big_price P L) as Bp.
 pose proof (pow4_L p) as E1. rewrite <-p4_eq in E1.
 replace (S p) with (2*P+4) in E1 by (unfold p;lia). rewrite S4 in E1.
 pose proof (pow4_L (p-1)) as E2. rewrite <-p4_eq in E2.
 replace (S (p-1)) with (2*P+3) in E2 by (unfold p;lia). rewrite S3 in E2.
 pose proof (bneed_Z p) as N1. pose proof (bneedV_Z p ltac:(unfold p;lia)) as N2.
 rewrite LpF_eq in N1,N2.
 unfold priceB,frozenCost in Pr. fold p in Pr.
 set (T:=(p4 P*p4 P)%Z) in *. assert (T0:(4096<=T)%Z) by (unfold T;nia).
 assert (T1:(p4 P<=T)%Z) by (unfold T;nia).
 assert (Le:(bneed p<=g)%N) by lia.
 split;[|split].
 - unfold p in *. unfold bchk. rewrite (child_length _ (proj1 (proj2 R))).
   rewrite Nat.eqb_refl,(proj2 (Nat.leb_le 1 (2*P+3)) ltac:(lia)),(proj2 (N.leb_le _ _) Le). reflexivity.
 - unfold between. lia.
 - intro Rs. unfold residueB,frozenCost in Rs. fold p in Rs. unfold rN in *.
   assert (Eq:(g-bneedV p=(g-bneed p)+2*(lin3b1_jump.LpN p-lin3b1_jump.LpN (p-1))*4)%N) by lia.
   rewrite Eq,N.Div0.mod_add in Rs. exact Rs.
Qed.
End lin3h100_tail.

Module lin3f54_fee.
Import lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e41_tow lin3e42_fast Individual62 ES_v3 lin3e9_unit lin3e9_inv lin3e20_zone List
 Arith Lia NArith ZArith Bool lin3e227_upper lin3e525_tick lin3b1_jump lin3e714_train lin3e715_saved lin3e111_marg lin3e105_skel lin3e257_budget
 lin3e729_caller lin3e93_sweep lin3f27_link lin3f31_pair lin3f31_ten lin3e38_sz lin3e297_threshold lin3e288_reserve lin3e767_fund lin3e736_bare
 lin3e570_block lin3e722_price lin3e707_cost ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX p4 BQ.
Definition feeOK2 P y :=
 (forall q,q<=limit P -> (BQ q<=Z.of_N y)%Z) /\ (Z.of_N y<=64*p4 (Pnx P))%Z /\ rN y=3.
Lemma cost_band P : RegSz P -> (0<=KR P+tollL P<=64*p4 P /\ (KR P+tollL P) mod 4=0)%Z.
Proof.
 intro R. pose proof (costs_positive P R) as [A B].
 pose proof (KR_R P R) as K. pose proof (UK_R P R) as U. pose proof (L_A P R) as L.
 pose proof (n_A P R) as N. unfold tollL. rewrite p4_eq. split;[lia|]. rewrite K,U.
 replace (24*Z.of_N (LpN P)-9*Z.of_nat P-4+(8*Z.of_N (LpN P)-3*Z.of_nat P-4))%Z
  with (4*(8*Z.of_N (LpN P)-3*Z.of_nat P-2))%Z by ring.
 rewrite Z.mul_comm. apply Z_mod_mult.
Qed.
Lemma next_scale P : (4096*p4 P<=p4 (Pnx P))%Z.
Proof.
 pose proof (p4_le (P+6) (Pnx P) ltac:(unfold Pnx;lia)) as H.
 rewrite !p4_eq in *. rewrite Nat2Z.inj_add,Z.pow_add_r in H by lia.
 change (4^Z.of_nat 6)%Z with 4096%Z in H. lia.
Qed.
Lemma hold_value P G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z ->
 (Z.of_N (hold P G a)=Z.of_N G-4+4*a-(KR P+tollL P) /\
  Z.of_N G-4-64*p4 P<=Z.of_N (hold P G a)<=Z.of_N G)%Z.
Proof.
 intros R [[Lo Hi] _] A0 A1. destruct (cost_band P R) as [[C0 C1] _].
 pose proof (next_scale P) as S4. pose proof (big_price P ltac:(pose proof (proj1 R);lia)) as B.
 pose proof (KR_R P R) as K. pose proof (L_A P R) as L. pose proof (n_A P R) as N.
 pose proof (costs_positive P R) as [_ T0].
 unfold hold,gz. rewrite Z2N.id by lia. rewrite p4_eq in *. split;lia.
Qed.
Theorem hold_fee P G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z ->
 feeOK2 P (hold P G a) /\ (64*p4 P<Z.of_N (hold P G a))%Z.
Proof.
 intros R T A0 A1. destruct (hold_value P G a R T A0 A1) as [E [Lo Hi]].
 destruct T as [[G0 G1] Gr]. destruct (cost_band P R) as [_ Cm].
 pose proof (next_scale P) as S4. pose proof (proj1 R) as L976.
 pose proof (big_price P ltac:(lia)) as B.
 split;[split;[|split]|].
 - intros q Q. pose proof (small_cost P q ltac:(lia) ltac:(unfold limit in Q;lia)). lia.
 - lia.
 - apply Nat2Z.inj. unfold rN in *. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z.
   apply (f_equal Z.of_nat) in Gr. rewrite N_nat_Z,N2Z.inj_mod in Gr. change (Z.of_N 4) with 4%Z in Gr.
   rewrite E. change (Z.of_nat 3) with 3%Z in *.
   replace (Z.of_N G-4+4*a-(KR P+tollL P))%Z with (Z.of_N G+(-(KR P+tollL P))+(a-1)*4)%Z by ring.
   rewrite Z_mod_plus_full. rewrite Z.add_mod,Gr by lia.
   rewrite (Z.mod_opp_l_z _ 4) by (lia||exact Cm). reflexivity.
 - lia.
Qed.
Theorem hold_refuted P G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z -> ~feeOK P (hold P G a).
Proof.
 intros R T A0 A1 F. pose proof (proj2 (hold_fee P G a R T A0 A1)) as Big.
 destruct (F 0 ltac:(unfold limit;lia)) as [[_ U] _]. lia.
Qed.
Definition botGuard2 P fr (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | Some y,None => fr<>FV /\ G=sixGap P /\ feeOK2 P y
 | _,_ => botGuard1 P fr v
 end.
Theorem phase_one_guard d r y fr :
 let P:=dP d in let j:=thirdLength y in
 RegA P -> P mod 4=0 -> (2<=dlam d)%Z -> y=S (thirdDate j) ->
 (forall i,localDate j<i<=localDate j+4 -> earlyPrice P (rowPrice d r i)) ->
 (fr<>FV -> botGuard2 P fr (returnFields d r y)) /\ ~botGuard1 P fr (returnFields d r y).
Proof.
 intros P j R D Lm Y Pay.
 pose proof (gap_reserve d r (localDate j) R D ltac:(intros i I;apply Pay;lia)) as T.
 rewrite (kept_gap d r j Lm) in T. fold P in T.
 destruct (Pay (thirdDate j) ltac:(unfold thirdDate,localDate;lia)) as (X0 & X1 & _).
 rewrite (phase_one d r y Y). fold j. unfold slotFee. fold j P.
 split.
 - intro J. cbn. split;[exact J|]. split;[reflexivity|].
   exact (proj1 (hold_fee P _ _ (proj1 R) T X0 X1)).
 - cbn. intros (_ & _ & F). exact (hold_refuted P _ _ (proj1 R) T X0 X1 F).
Qed.
Import lin3e42_fast lin3e93_sweep.
End lin3f54_fee.

Module lin3f55_rows.
Import List lin3e695_drop lin3e41_tow lin3e20_zone lin3f10_guard lin3e716_iter lin3e714_train lin3e725_tag lin3e257_budget lin3f26_generic
 lin3f27_link lin3f27_fold lin3f54_fee.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX lin3e93_sweep.p4
 lin3e111_marg.BQ.
Definition rowGuard2 mg d r u m (v:lin3e257_budget.fields) fr lo hi :=
 let P:=dP d in let t:=m-u in let h:=u/2 in let c:=savedCount d r u h t in
 rOK mg /\ rOK (mg+2) /\ 128<=P /\ linedUp d /\
 (0<t -> paidOK d r u /\ midOK d r u /\ leanOK d r u) /\
 row_guards d r u h t /\ pricesFit d r m c /\
 (0<t -> afterGaps fr c<>FV) /\
 botGuard2 P (midFront fr c t) v /\
 64<=lo /\ Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+midLow d r u m /\ hi+rowGrow d r u m+3<=limit P.
End lin3f55_rows.

Module lin3f80_f26_generic.
Import lin3b2_rle lin3e0_fastphi lin3e9_unit lin3e20_zone lin3e41_tow lin3e108_l1 lin3e111_marg lin3e227_upper lin3e331_unit lin3e525_tick
 lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop lin3e714_train lin3e715_saved lin3e716_rear lin3e717_paid lin3e718_object lin3e594_prefix
 lin3e716_iter lin3e695_drop lin3e725_tag lin3f17_item lin3f17_row lin3e93_sweep.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Section Row.
Variables (d:ldat) (r:Z) (u0:nat).
Hypothesis Hreg:128<=dP d.
Hypothesis Hlined:linedUp d.
Hypothesis Hpaid:forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> 0<h -> y<=limit P -> (tollL P<=x)%Z -> endBounds P y (Z.to_N (x-tollL P)).
Hypothesis Hmid:forall u y K,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> y<=limit P -> (x<tollL P)%Z -> dropAt d x K -> (BQ y<=Z.of_N (6*LpF K))%Z.
Hypothesis Hend:forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 let D:=(tollL P-x)%Z in let g:=(Z.of_N (gapAt d r u h)-4*D-12)%Z in
 u0<=u -> y<=limit P -> (AP P<x<tollL P)%Z ->
 (0<=3*D+12<=64*p4 P)%Z /\ endBounds P y (Z.to_N g).
Definition row_guards u m t :=
 forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 0<h /\ h+2<=z /\ canKeep d r v z /\ pricesFit d r v z.
Lemma row_remaining u m j :
 let gs:=skipn j (passGaps d r u m) in
 pricesFit d r u m -> length gs=m-j /\ Forall (taggedGap (dP d)) gs.
Proof.
 intros gs [L G]. split;[unfold gs;now rewrite length_skipn,L|].
 rewrite <-(firstn_skipn j _) in G. apply Forall_app in G. exact (proj2 G).
Qed.
Lemma row_paid_c mg f u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h -> h<m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+3+(m-h)+(if f then 1 else 0)) 3 e /\
  forall B,den (paidRear d r u h (remainderAt d r u m h B)) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H J G Q V Pay A.
 assert (L:128<=P) by exact Hreg.
 set (hs:=skipn h (passGaps d r u m)).
 destruct (row_remaining u m h G) as [Len T]. fold hs in Len,T.
 pose proof (Hpaid u (q+P+1) U H ltac:(fold P;lia) Pay) as E.
 destruct (lin3f17_item.paid_train mg _ _ R (rowK_ok f) P q s L Q ltac:(lia) A) as (a & Tr & Va).
 destruct (row_unit mg P f s a _ _ hs (q+P+1) R L ltac:(lia) ltac:(lia) ltac:(lia) T E Tr Va)
   as (v & e & O & X & M).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vtrainC_okL _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+(m-h)+(if f then 1 else 0)) with (q+P+1+3+length hs-(if f then 0 else 1))
     by (destruct f;lia). exact M.
 - intro B. unfold paidRear,remainderAt. fold P hs.
   rewrite (view_unit [sixGap P] P _ (trailRuns hs B) ltac:(clear - L P;lia)),trailRuns_den,markers. reflexivity.
Qed.
Lemma row_lean_c mg f u q s p gs :
 let h:=wideMarker d r u in let P:=dP d in
 let x:=valueAt d r u h in
 (1<=mg)%Z -> u0<=u -> 0<length gs -> Forall (taggedGap P) gs ->
 64<=q -> q+P+5+length gs<=limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+4+length gs+(if f then 1 else 0)) 3 e /\
  forall B,den (leanRear d r u h p (trailRuns gs B)) 0inf=obj (den B 0inf).
Proof.
 intros h P x R U J T Q V E D A.
 assert (L:128<=P) by exact Hreg.
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (Hmid u (S (S q+j)) p U ltac:(fold P;unfold j;lia) (proj2 E) D) as G.
 destruct (Hend u (q+P+2) U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold h P x in Z0. clear - E F P Z0 x;lia. }
 assert (Z4:(4<=Z.of_N (t-2)%N)%Z) by (unfold t;lia).
 destruct (lin3f17_item.lean_train mg _ _ R (rowK_ok f) P p q s t L F Q ltac:(lia) A Z4 Z1 G)
   as (a & Tr & Va).
 fold j in Tr.
 destruct (row_unit mg P f s a _ _ gs (q+P+2) R L ltac:(clear - F Hreg P Q Z4 t;lia) ltac:(clear - P V;lia) J T Out Tr Va)
   as (v & e & O & X & M).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vtrainC_okL _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+4+length gs+(if f then 1 else 0)) with (q+P+2+3+length gs-(if f then 0 else 1))
     by (destruct f;(clear - F Hreg J P Q Z4 t x;lia)). exact M.
 - intro B.
   match type of Out with endBounds _ _ ?g =>
     change (leanRear d r u h p (trailRuns gs B)) with
       (trailRuns (sixGap P::leanGs p j t) (runsA p (Some g) (trailRuns gs B))) end.
   rewrite (view_unit (sixGap P::leanGs p j t) p _ (trailRuns gs B) ltac:(lia)),trailRuns_den,markers.
   reflexivity.
Qed.
Theorem row_turn_c mg f u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h -> h+2<=m ->
 canKeep d r u m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+3+(m-h)+(if f then 1 else 0)) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H J (_ & _ & F & X & _) G Q V A.
 destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
 - pose proof Cost as Cost2. apply Z.leb_le in Cost2.
   destruct (row_paid_c mg f u m q s R U H ltac:(fold h;lia) G Q V Cost2 A)
     as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split;[exact M|].
   intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
 - pose proof Cost as Cost2. apply Z.leb_gt in Cost2.
   set (gs:=skipn (S h) (passGaps d r u m)).
   destruct (row_remaining u m (S h) G) as [Len T]. fold gs in Len,T.
   pose proof (proj2 (aligned_drop d _ (Hlined) X (conj F Cost2))) as D.
   destruct (row_lean_c mg f u q s (fall d (valueAt d r u h)) gs R U ltac:(lia) T Q
     ltac:(fold h P;lia) (conj F Cost2) D A) as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split.
   + replace (q+P+3+(m-h)) with (q+P+4+length gs) by lia. exact M.
   + intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
Qed.
Theorem row_rewind_c mg u m t :
 let P:=dP d in
 (1<=mg)%Z -> u0<=u -> row_guards u m t ->
 forall (f:bool) w s,64<=w -> w+t*(P+3)+m+1+(if f then 1 else 0)<=limit P+savedCount d r u m t ->
 rowAt mg P f w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P (match t with 0=>f | S _=>false end) y 3 e /\
  y+savedCount d r u m t=w+t*(P+3)+m+(match t with 0=>0 | S _=>if f then 1 else 0 end) /\
  forall B,den (rearAfter d r u m t B) 0inf=obj (den B 0inf).
Proof.
 intros P R U. induction t as [|t IH];intros Can f w s Q L A.
 - pose proof (lin3f79_base.vtrainC_okL [] s s eq_refl) as Run0.
   do 2 eexists. exists s,w. split;[exact Run0|]. split;[exact A|].
   split;[cbn [Nat.mul savedCount];lia|]. intro B. reflexivity.
 - destruct (Can t (Nat.lt_succ_diag_r _)) as (H & J & Step & G).
     set (z:=savedCount d r u m t) in *. set (h:=wideMarker d r (u+t)) in *.
   assert (Z:z<=m).
   { unfold z. clear -Can. induction t as [|t IH0];[exact (le_n _)|].
     pose proof (proj1 (proj2 (Can t ltac:(lia)))) as V.
     specialize (IH0 (fun a X=>Can a ltac:(lia))). cbn [savedCount]. lia. }
   cbn [savedCount] in L. fold h in L.
   rewrite Nat.mul_succ_l in L |- *.
   destruct (row_turn_c mg f (u+t) z w s R ltac:(lia)
     H J Step G Q ltac:(fold h P;destruct f;lia) A) as (o1 & l1 & v & Run & D & I1).
   fold h P in D,I1.
   destruct (IH (fun a X=>Can a ltac:(clear - X;lia)) false (w+P+3+(z-h)+(if f then 1 else 0)) v
      ltac:(clear - Hreg J P Q h z;lia) ltac:(fold z;destruct f;(clear - J L P h z;lia)) D)
      as (o2 & l2 & e & y & Path & Rw & Y & I2).
   exists (fun x=>o1 (o2 x)),(l1+l2),e,y.
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|].
   split;[destruct t;exact Rw|].
   split.
   + cbn [savedCount]. fold h. fold z in Y. destruct t,f;(clear - J P Y h z;lia).
   + intro B. cbn [rearAfter]. fold z. rewrite I1,I2. reflexivity.
Qed.
End Row.
End lin3f80_f26_generic.

Module lin3f80_f54_fee.
Import List lin3e51_sweepv lin3e718_object lin3f17_item lin3f23_read lin3b2_rle lin3e17_val lin3e20_zone lin3e525_tick lin3f10_guard lin3e714_reserve
 lin3e714_train lin3e729_slots lin3e93_sweep lin3f27_link lin3f31_ten lin3e714_step lin3e707_cost lin3f54_fee.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX p4
 lin3e111_marg.BQ.
Lemma bottom_fee2 mg P fr y q s :
 rOK mg -> 128<=P -> fr<>FV -> feeOK2 P y -> Z.to_nat (mg-536870912)+(Pnx P+34)<=q+P -> q+P+4<=limit P ->
 frontAt mg P fr q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+1) (Pnx P) (match fr with FE=>FV | _=>FE end) (q+P+4) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L J (Fl & Fu & Fr) Q Lim H. unfold frontAt in *.
 assert (R:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Jk:fK fr<>KV) by (destruct fr;try discriminate;congruence).
 destruct (lin3f17_item.paid_train mg (fK fr) (fH fr) R Jk P q s L ltac:(unfold Pnx in Q;lia) ltac:(lia) H) as (a & Tr & Va).
 unfold lin3f17_item.creditG in Va.
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as V1.
 pose proof (lin3e707_cost.small_cost (Pnx P) (q+P+1) ltac:(unfold Pnx;lia)
   ltac:(pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia));change ((4*Pnx P+16)^2) with (limit (Pnx P));lia)) as S0.
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Bp.
 pose proof (Fl (q+P+1) ltac:(lia)) as A.
 replace (q+P+4) with (3+(q+P+1)) by lia.
 assert (O:exists e,vobj s (OA (sixGap P::dtsN P) y)=Some e /\
   margin (mg+1) (p4 (Pnx P)) (fK (match fr with FE=>FV | _=>FE end)) (fH (match fr with FE=>FV | _=>FE end)) (3+(q+P+1)) 3 e).
 { destruct fr;cbn [fK fH] in *;[| |congruence].
   - destruct (lin3e714_step.bank_end (mg+1) (p4 (Pnx P)) KE 0 (q+P+1) a y KV 0 (3+(q+P+1)) ltac:(lia)
       S0 Bp ltac:(unfold Pnx in Q;lia) ltac:(discriminate) V1 A Fu eq_refl) as (u & F & V).
     rewrite Fr in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V).
   - destruct (lin3e714_step.bank_end (mg+1) (p4 (Pnx P)) K1 1 (q+P+1) a y KE 0 (3+(q+P+1)) ltac:(lia)
       S0 Bp ltac:(unfold Pnx in Q;lia) ltac:(discriminate) V1 A Fu eq_refl) as (u & F & V).
     rewrite Fr in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V). }
 destruct O as (e & O & M).
 do 2 eexists. exists e. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|]. split;[exact M|].
 intro T. rewrite (view_unit [sixGap P] P y T ltac:(lia)). reflexivity.
Qed.
Theorem bottom_link2 mg P fr v q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> botGuard2 P fr v -> botRoom P v (q-Z.to_nat (mg-536870912)) -> q+3*P+12<=limit P ->
 frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront fr v) q' e /\ q+botLow P v<=q'<=q+3*P+9 /\
  forall T,den (slotRuns P v T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L G Q Lim H. destruct v as [[[n G0] a] b].
 destruct a as [y|],b as [g|];
  try exact (lin3f80_f31_ten.bottom_link1 mg P fr _ q s R0 R2 L G Q Lim H).
 destruct G as (J & -> & Fee). cbn [botRoom] in Q.
 destruct (bottom_fee2 mg P fr y q s R0 L J Fee ltac:(lia) ltac:(lia) H) as (o & l & e & Run & M & D).
 exists o,l,e. exists (q+P+4). split;[exact Run|]. split;[exact M|]. split;[cbn [botLow];lia|exact D].
Qed.
End lin3f80_f54_fee.

Module lin3f80_f55_rows.
Import List lin3e766_roll lin3e41_tow lin3b2_rle lin3e20_zone lin3e331_unit lin3f10_guard lin3e716_iter lin3f17_row lin3e93_sweep lin3f27_link
 lin3f27_fold lin3f31_ten lin3f55_rows.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX p4 lin3e111_marg.BQ.
Theorem row_link2 mg d r u m v fr lo hi q s :
 let P:=dP d in
 rowGuard2 mg d r u m v fr lo hi -> lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (rowFront d r u m v fr) q' e /\
  q<=q'<=q+rowGrow d r u m /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P G Q H. unfold rowGuard2,rowGrow,midLow,rowFront,rowRuns,afterPasses in *. cbv zeta in G. fold P in G|-*.
 remember (m-u) as t eqn:Et.
 remember (savedCount d r u (u/2) t) as c eqn:Ec.
 destruct G as (R0 & R2 & L & Ln & Lean & Gd & [Len Tg] & Nv & Bg & Lo & Mid & Hi).
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (gaps_front mg P fr _ q s R1 L Tg ltac:(lia) ltac:(rewrite Len;lia) H) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 destruct t as [|a].
 - cbn [midFront rearAfter] in *. rewrite <-Ec in Mid.
   destruct (lin3f80_f54_fee.bottom_link2 mg P (afterGaps fr c) v (q+c-gapAdj fr c) e1 R0 R2 L Bg (botRoom_weak P v ((q+c-gapAdj fr c)-Z.to_nat (mg-536870912)) ltac:(lia)) ltac:(lia) M1) as (o & l & e & q' & Run & M & W & D).
   do 3 eexists. exists q'.
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run)|]. split;[exact M|]. split;[lia|].
   intro T. rewrite trailRuns_den,markers,D. reflexivity.
 - cbn [midFront] in *. specialize (Nv ltac:(lia)).
   destruct (Lean ltac:(lia)) as (Hp & Hm & He).
   set (f:=match afterGaps fr c with F1=>true | _=>false end).
   assert (M1':lin3f17_row.rowAt mg P f (q+c-gapAdj fr c) 3 e1).
   { unfold f. unfold frontAt in M1. destruct (afterGaps fr c);[exact M1|exact M1|congruence]. }
   destruct (lin3f80_f26_generic.row_rewind_c d r u L Ln Hp Hm He mg u (u/2) (S a) R1 (le_n u) Gd f (q+c-gapAdj fr c) e1 ltac:(lia)
     ltac:(fold P;rewrite <-Ec;destruct f;lia) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
   fold P in Sz. rewrite <-Ec in Sz.
   assert (Y:y+gapAdj fr c=q+S a*(P+3)+u/2+(if f then 1 else 0)) by lia.
   destruct (lin3f80_f54_fee.bottom_link2 mg P FE v y e2 R0 R2 L Bg (botRoom_weak P v (y-Z.to_nat (mg-536870912)) ltac:(clear - Adj Et L Lo Mid P Q Sz Y f;lia)) ltac:(destruct f;(clear - Adj Ec Et Hi L Lo P Q Sz Y;lia)) M2)
     as (o & l & e & q' & Run & M & W & D).
   do 3 eexists. exists q'.
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run))|].
   split;[exact M|]. split;[destruct f;(clear - Adj Ec Et L Lo P Q Sz W Y;lia)|].
   intro T. rewrite trailRuns_den,markers,D2,D. reflexivity.
Qed.
End lin3f80_f55_rows.

Module lin3i20_kinds.
Import lin3e20_zone lin3e105_skel lin3e257_measured lin3e714_train lin3e715_saved lin3e720_land lin3e724_tok lin3e551_gap lin3e668_law lin3e257_forget
 lin3e504_hist lin3e549_second lin3e259_index.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e27_geo.lam2.
Lemma rich_tagged P v : richToken P v -> lin3e715_saved.taggedGap (Pnx P) (Z.to_N v).
Proof.
 intros ((A & B) & M). pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0.
 assert (V:(0<=v)%Z) by lia.
 split.
 - unfold lin3e714_train.ranged. rewrite Z2N.id by exact V. lia.
 - assert (E:(Z.to_N v mod 4=3)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod. rewrite Z2N.id by exact V. exact M. }
   unfold lin3e105_skel.rN. rewrite E. reflexivity.
Qed.
Lemma slots_zero k C : 12<=C -> C mod 4=0 ->
 let u:=S (finalCall C) in let v:=launch u in
 slots k C=(markerAt 2 v,Z.to_N (normalGap k u),None,None).
Proof.
 intros L M u v. unfold slots. cbv zeta. rewrite (tail_phase C L),M. fold u v.
 change (atR (lowD k 3) 0 (lin3e504_hist.due k v,(markerAt 2 v,Z.to_N (normalGap k u),None,None)))
  with (lin3e504_hist.due k v,(markerAt 2 v,Z.to_N (normalGap k u),@None N,@None N)).
 reflexivity.
Qed.
End lin3i20_kinds.

Module lin3v10_slot.
Import lin3e223_place lin3e257_measured lin3e525_tick lin3e720_land lin3e722_price lin3e724_origin lin3e551_gap lin3e668_law lin3e257_forget
 lin3e257_gate lin3e42_fast lin3e548_cut lin3e288_reserve lin3e504_hist lin3e549_second lin3e259_index.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e27_geo.lam2 lin3e9_unit.KR lin3e227_upper.tollL
 lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token.
Lemma slots_one k C : 12<=C -> C mod 4=1 ->
 let u:=S (finalCall C) in let v:=launch u in let d:=lowD k 3 in let n:=markerAt 2 v in
 slots k C=(S n,sixGap (upperP k),
   Some (hold (upperP k) (Z.to_N (normalGap k u)) (outR d (lin3e504_hist.due k v) n)),None).
Proof.
 intros L M u v d n. unfold slots. cbv zeta. rewrite (tail_phase C L),M. fold u v d n.
 change (atR d 1 (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None)))
  with (moveR d (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None))).
 unfold moveR. cbn [fst snd]. reflexivity.
Qed.
Local Transparent lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF
 lin3e257_div.token.
Theorem root_slots_one k C :
 6<=k -> firstOver k C -> 12<=C -> C mod 4=1 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)=(lin3f27_link.FV,3).
Proof.
 intros K F L M. rewrite (slots_one k C L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+1=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 pose proof (regA_PL k 1 ltac:(lia)) as R.
 assert (E:earlyPrice (upperP k) (outR (lowD k 3) (lin3e504_hist.due k v) (markerAt 2 v))).
 { exact (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)). }
 pose proof (return_price k C u K F (proj2 V)) as Rt.
 pose proof (lin3i20_kinds.rich_tagged _ _ Rt) as T.
 destruct E as (X0 & X1 & _).
 destruct (lin3f54_fee.hold_fee (upperP k) _ _ (proj1 R) T X0 X1) as [(Fl & Fu & Fr) Big].
 pose proof (lin3f27_link.p4_nonneg (upperP k)) as N0.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
   unfold lin3i42_link.feeRange. split;[lia|exact Fu].
 - cbn [lin3i42_link.botG fst snd]. rewrite Fr. reflexivity.
Qed.
End lin3v10_slot.

Module lin3i12_fee.
Import lin3e20_zone lin3e41_tow lin3e105_skel lin3e111_marg lin3e714_train lin3e93_sweep lin3e729_caller lin3e565_seed lin3e565_tail lin3e525_tick
 lin3e566_core lin3e722_price lin3e725_tag lin3e570_row lin3e570_block lin3e767_fund lin3e42_fast.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e27_geo.lam2.
Definition feeForm (d:ldat) (r:Z) (u:nat) : Prop :=
 let P:=dP d in
 exists n y,returnFields d r u=(n,sixGap P,Some y,None) /\
  lin3h100_zone.between P (Pnx P) y /\ rN y=3 /\ (64*p4 P<Z.of_N y)%Z /\
  forall q,q<=lin3e714_train.limit P -> (BQ q<=Z.of_N y)%Z.
Theorem fee_alone d r u :
 let P:=dP d in
 RegA P -> P mod 4=0 -> (2<=dlam d)%Z -> u=S (thirdDate (thirdLength u)) ->
 (forall i,1<=i<u -> earlyPrice P (rowPrice d r i)) -> feeForm d r u.
Proof.
 intros P R D Lm Y Pay. unfold feeForm. fold P.
 assert (Pay':forall i,localDate (thirdLength u)<i<=localDate (thirdLength u)+4 -> earlyPrice P (rowPrice d r i)).
 { intros i I. apply Pay. unfold localDate,thirdDate in *. lia. }
 destruct (lin3f54_fee.phase_one_guard d r u lin3f27_link.FE R D Lm Y Pay') as [G _].
 specialize (G ltac:(discriminate)).
 pose proof (lin3e736_bare.gap_reserve d r (localDate (thirdLength u)) R D ltac:(intros i I;apply Pay';lia)) as T.
 rewrite (kept_gap d r (thirdLength u) Lm) in T. fold P in T.
 destruct (Pay' (thirdDate (thirdLength u)) ltac:(unfold thirdDate,localDate;lia)) as (X0 & X1 & _).
 destruct (lin3f54_fee.hold_fee P _ _ (proj1 R) T X0 X1) as [(Fl & Fu & Fr) Big].
 rewrite (phase_one d r u Y). fold P.
 do 2 eexists. split;[reflexivity|]. unfold slotFee. fold P.
 pose proof (lin3f27_link.p4_nonneg P) as N0.
 split;[split;[lia|exact Fu]|]. split;[exact Fr|]. split;[exact Big|exact Fl].
Qed.
Lemma basic_early d r u m v i :
 lin3f59_rows.basicRow (d,r,u,m,v) -> 1<=i<u -> earlyPrice (dP d) (rowPrice d r i).
Proof.
 intros (_ & _ & Pl & M & _ & F) I.
 destruct (price_bounds d r i (F i ltac:(lia))) as [L U].
 split;[exact L|]. split;[lia|].
 exact (plain_digit d r i (i/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)).
Qed.
Lemma basic_fee d r u m v :
 lin3f59_rows.basicRow (d,r,u,m,v) -> (2<=dlam d)%Z -> u=S (thirdDate (thirdLength u)) -> feeForm d r u.
Proof.
 intros B L Y. pose proof B as (_ & R & Pl & _).
 apply (fee_alone d r u R (proj1 (proj2 Pl)) L Y). intros i I. exact (basic_early d r u m v i B I).
Qed.
End lin3i12_fee.

Module lin3i09_slots.
Import lin3e20_zone lin3e35_kap lin3e41_tow lin3e223_place lin3e257_measured lin3e27_geo lin3e720_land lin3e722_price lin3e724_origin lin3e724_tok
 lin3e724_save lin3e735_fee lin3e551_gap lin3e668_law lin3e257_forget lin3e257_gate lin3e257_budget lin3e42_fast lin3e548_cut lin3e288_reserve
 lin3e504_hist lin3e549_second lin3e259_index.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lam2.
Lemma word_guard (P n:nat) (G:N) (a b:Z) :
 RegA P -> P mod 4=0 -> earlyPrice P a -> earlyPrice P b -> richToken P (Z.of_N G) ->
 lin3h99_word.botGuardW P lin3f27_link.FE (n,middleFee P b,None,Some (save P G a b)).
Proof.
 intros R D A B Zr. unfold lin3h99_word.botGuardW.
 pose proof (saved_price P a b (Z.of_N G) R D A B Zr) as S0. cbv zeta in S0.
 rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[exact D|].
 split;[exact (middle_price P b R D B)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
Lemma two_next d r r' (n:nat) (G:N) :
 localNext d r' (localNext d r (n,G,None,None))=
 (S n,middleFee (dP d) (outR d r' (S n)),None,Some (save (dP d) G (outR d r n) (outR d r' (S n)))).
Proof. reflexivity. Qed.
Lemma slots_two k C : 12<=C -> C mod 4=2 ->
 let u:=S (finalCall C) in let v:=launch u in let d:=lowD k 3 in let n:=markerAt 2 v in
 slots k C=(S n,middleFee (upperP k) (outR d (scaleR d (lin3e504_hist.due k v)) (S n)),None,
   Some (save (upperP k) (Z.to_N (normalGap k u)) (outR d (lin3e504_hist.due k v) n)
     (outR d (scaleR d (lin3e504_hist.due k v)) (S n)))).
Proof.
 intros L M u v d n. unfold slots. cbv zeta. rewrite (tail_phase C L),M. fold u v d n.
 change (atR d 2 (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None)))
  with (moveR d (moveR d (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None)))).
 unfold moveR. cbn [fst snd]. exact (two_next d _ _ n _).
Qed.
Theorem root_slots_two k C :
 6<=k -> firstOver k C -> 12<=C -> C mod 4=2 ->
 lin3h99_word.botGuardW (upperP k) lin3f27_link.FE (slots k C).
Proof.
 intros K F L M. rewrite (slots_two k C L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+2=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 assert (M1:S (markerAt 2 v)=markerAt 2 (S v)).
 { unfold markerAt,v,launch. rewrite !Nat.sub_diag,!Nat.add_0_l.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 apply word_guard.
 - exact (regA_PL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - exact (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)).
 - change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)),M1.
   exact (earlier k C (S v) K F ltac:(lia) ltac:(lia)).
 - pose proof (return_price k C u K F (proj2 V)) as Rt.
   assert (N0:(0<=normalGap k u)%Z).
   { destruct Rt as ((A & _) & _). pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k))). lia. }
   rewrite Z2N.id by exact N0. exact Rt.
Qed.
End lin3i09_slots.

Module lin3v15_mid.
Import lin3e9_unit lin3e38_sz lin3e223_place lin3e257_measured lin3e27_geo lin3e93_sweep lin3e720_land lin3e722_price lin3e735_fee lin3e551_gap
 lin3e668_law lin3e257_gate lin3e42_fast lin3e548_cut lin3e504_hist lin3e259_index.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lam2.
Lemma two_gap_big k C :
 6<=k -> firstOver k C -> 12<=C -> C mod 4=2 ->
 let '(_,G,_,_):=slots k C in (65*p4 (upperP k)+4<=Z.of_N G)%Z.
Proof.
 intros K F L M. rewrite (lin3i09_slots.slots_two k C L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+2=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 assert (M1:S (markerAt 2 v)=markerAt 2 (S v)).
 { unfold markerAt,v,launch. rewrite !Nat.sub_diag,!Nat.add_0_l.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 assert (E:earlyPrice (upperP k) (outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v)))).
 { change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)),M1.
   exact (earlier k C (S v) K F ltac:(lia) ltac:(lia)). }
 destruct E as (Y0 & _).
 pose proof (regA_PL k 1 ltac:(lia)) as RA. change (RegA (upperP k)) in RA.
 pose proof (lin3e722_cap.og_full (upperP k) RA) as O. cbv zeta in O.
 pose proof (A_big (upperP k) (proj1 RA)) as Ab.
 unfold lin3e735_fee.middleFee. rewrite p4_eq.
 revert Y0 O Ab.
 generalize (outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v))),
  (lin3e27_merge.OGc (S (upperP k)) (KR (upperP k)) true),(4^Z.of_nat (upperP k))%Z.
 intros y o A Y0 O Ab. rewrite Z2N.id by nia. nia.
Qed.
End lin3v15_mid.

Module lin3x05_slot.
Import lin3e20_zone lin3e223_place lin3e257_measured lin3e525_tick lin3e27_geo lin3e93_sweep lin3e720_land lin3e722_price lin3e724_origin lin3e735_fee
 lin3e551_gap lin3e668_law lin3e257_gate lin3e505_pay lin3e548_cut lin3e288_reserve lin3e504_hist lin3e549_second lin3e259_index lin3v10_slot
 lin3i09_slots.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lam2.
Lemma launch_one C : 12<=C -> C mod 4=1 -> C=S (launch (S (finalCall C))).
Proof.
 intros L M. unfold launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Lemma final_same C : 12<=C -> C mod 4<>3 -> finalCall (S C)=finalCall C.
Proof.
 intros L M. unfold finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)). pose proof (Nat.div_mod (S C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S C-12) 4 ltac:(lia)). lia.
Qed.
Lemma final_next C : 12<=C -> C mod 4=3 -> finalCall (S C)=S (finalCall C).
Proof.
 intros L M. unfold finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)). pose proof (Nat.div_mod (S C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S C-12) 4 ltac:(lia)). lia.
Qed.
Lemma mod_next C a : C mod 4=a -> a<3 -> S C mod 4=S a.
Proof.
 intros M A. pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.div_mod (S C) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S C) 4 ltac:(lia)). lia.
Qed.
Lemma mark_odd C : C mod 2=1 -> markerAt 2 (S C)=markerAt 2 C.
Proof.
 intro M. unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)).
 pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S C+1) 2 ltac:(lia)). lia.
Qed.
Theorem slots_step k C :
 let P:=upperP k in let x:=exitPay k C (markerAt 2 C) in
 6<=k -> firstOver k C -> 12<=C -> C mod 4=1 ->
 exists G a,rich P G /\ (0<=a)%Z /\
  slots k C=(markerAt 2 C,sixGap P,Some (hold P G a),None) /\
  slots k (S C)=(markerAt 2 (S C),middleFee P x,None,Some (save P G a x)).
Proof.
 intros P x K F L M. pose proof (launch_one C L M) as E.
 assert (O2:C mod 2=1).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia. }
 rewrite (mark_odd C O2).
 pose proof (slots_one k C L M) as S1.
 pose proof (slots_two k (S C) ltac:(lia) (mod_next C 1 M ltac:(lia))) as S2.
 rewrite (final_same C L ltac:(lia)) in S2. cbv zeta in S1,S2.
 set (u:=S (finalCall C)) in *. set (v:=launch u) in *.
 assert (U:4*u+7<C) by (rewrite E;unfold v,launch;lia).
 assert (J:S (markerAt 2 v)=markerAt 2 C).
 { rewrite E. unfold markerAt,v,launch.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 assert (X:outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v))=x).
 { change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)).
   rewrite J. unfold x,lin3h15_e505_pay.exitPay. rewrite E at 2. reflexivity. }
 rewrite X,J in S2. rewrite J in S1.
 exists (Z.to_N (normalGap k u)),(outR (lowD k 3) (lin3e504_hist.due k v) (markerAt 2 v)).
 pose proof (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)) as (A0 & _).
 split;[|split;[exact A0|split;[exact S1|exact S2]]].
 pose proof (lin3i20_kinds.rich_tagged _ _ (return_price k C u K F U)) as T.
 pose proof (return_price k C u K F U) as ((Lo & _) & _).
 unfold rich. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k)));lia).
 refine (Z.le_trans _ _ _ _ Lo).
 fold P. unfold Pnx. rewrite !p4_eq.
 replace (Z.of_nat (4*P+8))%Z with (Z.of_nat P+Z.of_nat P+(2*Z.of_nat P+8))%Z by lia.
 rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 replace (2*Z.of_nat P)%Z with (Z.of_nat P+Z.of_nat P)%Z by lia. rewrite Z.pow_add_r by lia.
 change (4^8)%Z with 65536%Z. nia.
Qed.
End lin3x05_slot.
