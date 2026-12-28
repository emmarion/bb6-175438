(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d0_to_e18_cycle e206_to_e482_bill e221_to_e308_gate e237_to_xx0_contact e252_to_e620_drop e270_to_e615_leaf e27_to_e38_up
 e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow e415_to_e415_join
 e445_to_i49_final e495_to_e498_short e516_to_e581_gate e573_to_e601_four e595_to_e595_mass ex6_to_ex6_row ex6_to_ex6_wave h17_to_x17_mark.
From L3 Require lin3ex6_rect.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h42_mass.
(* At the first two blocks the rectangle gives exactly the two payments
   needed for the ordinary row law. The child clock then scales that first
   payment at every date, even beyond the rectangle. *)
Import lin3e41_tow lin3e27_geo lin3e302_pure lin3e549_weight lin3e566_stream lin3e566_weight lin3e570_ready lin3h32_line.
Local Open Scope Z_scope.
Section Child.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variable U K : nat.
Local Notation P := (dP e).
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Local Notation r := (x 0%nat).
Hypothesis HR : lin3x17_row.rowRect e W x U K.
Hypothesis HU : (12<=U)%nat.
Hypothesis HK : (6<=K)%nat.

Lemma first_ready : rowReady e r 0.
Proof.
 apply lin3e583_block.route_ready;[exact (proj1 (proj2 HR))| |];
 apply (lin3ex6u_c_h50_bridge.rect_paid e W x U K HR);lia.
Qed.
Lemma clock_mass m :
 upMass e (childClock e r m)=lamNext l^Z.of_nat m*(factor P l*(cfL l 4 1*W)).
Proof.
 pose proof (start_mass _ _ first_ready) as M.
 rewrite (start_payment _ _ first_ready),(lin3ex6u_c_h50_bridge.base_mass e W x U K HR) in M.
 unfold childClock,childTerm,upMass. rewrite lin3h50_bridge.vL_input.
 unfold upMass in M. rewrite M. unfold childWeight,cfL.
 change (Z.of_nat (4-1)) with 3. change (Z.of_nat 1) with 1. rewrite Z.pow_1_r. ring.
Qed.
Lemma born_floor : 0<=kp -> 1<=dlo e -> 4^Z.of_nat P<=childClock e r 0.
Proof.
 intros Y Lo. pose proof HR as (D & A & _ & Hl & _ & _ & Test & _).
 pose proof (lin3ex6u_c_h50_bridge.tag_mass e W x U K HR 4 1 ltac:(lia)) as Core.
 set (c:=rowCore e r 0). change (massG e W (cfL l 4 1) c) in Core.
 pose proof (proj1 (proj1 (Test 4%nat 1%nat c ltac:(lia) ltac:(lia) ltac:(lia) Core))) as B.
 apply (lin3e415_floor.link_floor P l kp c _ A ltac:(lia)).
 - unfold vL. nia.
 - unfold vL. nia.
 - unfold massG in Core. rewrite Core. pose proof (clock_mass 0) as M.
   change (Z.of_nat 0) with 0 in M. rewrite Z.pow_0_r,Z.mul_1_l in M. exact M.
Qed.
End Child.
End lin3h42_mass.

Module lin3x12_v_h87_two.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e40_l3 lin3e39_inst lin3e223_place lin3e27_geo lin3h15_e504_hist lin3e41_fin lin3e302_pure lin3h32_line.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation okG := lin3h32_line.okG.
Lemma two_okP ka c v : (5<=ka)%nat -> lin3x17_row.occurs c ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*seed ka) ->
 lin3e40_l3.lo3K ka<=v<=lin3e40_l3.M3K ka -> okG (e2 ka) v.
Proof.
 intros K Q E Band.
 destruct (@lin3x17_row.value_any true ka v c ltac:(lia) E Q Band) as [Land Merge].
 split;[exact Band|]. split;[|exact Merge].
 exact Land.
Qed.
End lin3x12_v_h87_two.

Module lin3xk4_tight.
(* The price bound on a row supplies the top of its rectangle.
   The row law supplies its starting value from only two blocks in
   its parent. The arithmetic is common to all the child rows. *)
(* The lower end of the window of a row above row three lies under its start value. *)
Import Znumtheory Zpow_facts lin3e38_k2 lin3e35_kap lin3e93_sweep lin3e41_tow lin3e39_inst lin3e34_tr lin3e27_geo lin3e302_pure lin3e38_lvl lin3e42_fast
 lin3e15_ucls lin3e39_ncfz lin3h32_line lin3e581_range lin3e267_class lin3e270_range lin3h36_four lin3h41_four lin3h51_adm.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation PL := lin3e38_lvl.PL.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation factor := lin3e302_pure.factor.
Local Notation childH := lin3e581_range.childH.
Local Notation ucb3 := lin3e39_ncfz.ucb3.
Local Notation RloG := lin3e15_ucls.RloG.
Local Notation vL := lin3e27_geo.vL.
Local Opaque lamT.
Lemma low_end ka i : (3<=ka)%nat -> Z.of_N (lin3e15_ucls.RloG ucb3 (PL ka (S (S (S i)))))<=4^Z.of_nat (PL ka (S (S i))).
Proof.
 intro K3. pose proof (regA_PL ka (S (S i)) K3) as R. change (PL ka (S (S (S i)))) with (lin3e20_zone.Pnx (PL ka (S (S i)))).
 destruct R as ((Bd & _) & _). generalize dependent (PL ka (S (S i))). intros P Bd.
 pose proof (lin3e38_lvk.p4_lin P ltac:(lia)) as PL4. unfold lin3e15_ucls.RloG,lin3e20_zone.Pnx. change (lin3e15_ucls.ub ucb3) with 3%N. clear - Bd PL4. lia.
Qed.
(* A row's first mass and the price of the far corner bound all values
   in its rectangle, including the two exceptional rows at the bottom. *)
Lemma mass_window e W z U K :
 4<=dlam e -> 0<=W -> (K<=U)%nat -> massG e W 1 z -> dlo e<=z ->
 cfL (dlam e) U K*W<vL (dlam e) (dkap e) (dM e+1) ->
 forall u k v,(3*k<=2*u+2)%nat -> (u<=U)%nat -> (k<=K)%nat ->
   massG e W (cfL (dlam e) u k) v -> dlo e<=v<=dM e.
Proof.
 intros L HW HK M0 Lo Pt u k v J Hu Hk M.
 pose proof (lin3e555_order.gain_order (dlam e) u k U K ltac:(lia) ltac:(lia) HK Hu Hk) as C.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ HW C) as B.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ HW (cf_pos _ u k L)) as A.
 change (cfL (dlam e) u k*W<=cfL (dlam e) U K*W) in B.
 unfold massG in M,M0. unfold vL in M,M0,Pt. nia.
Qed.
(* Once the first two blocks are paid, all the tests in the child
   rectangle lie between its first value and its far corner. *)
Lemma clock_window e e1 W x U K U1 K1 :
 let W1:=factor (dP e) (dlam e)*(cfL (dlam e) 4 1*W) in
 let x1:=childClock e (x 0%nat) in
 rowRect e W x U K -> (12<=U)%nat -> (6<=K)%nat ->
 ChD e e1 -> 0<=dkap e -> 1<=dlo e -> dlo e1<=4^Z.of_nat (dP e) ->
 4<=dlam e1 -> (K1<=U1)%nat ->
 cfL (dlam e1) U1 K1*W1<vL (dlam e1) (dkap e1) (dM e1+1) ->
 0<=W1 /\
 (forall m,(m<=U1)%nat -> massG e1 W1 (dlam e1^Z.of_nat m) (x1 m)) /\
 (forall u k v,(3*k<=2*u+2)%nat -> (u<=U1)%nat -> (k<=K1)%nat ->
   massG e1 W1 (cfL (dlam e1) u k) v -> dlo e1<=v<=dM e1).
Proof.
 intros W1 x1 R HU HK (_ & EL & EK & _) Y Lo B Hl HK1 Pt.
 pose proof R as (_ & _ & _ & L & HW & _).
 assert (Pos:0<=W1).
 { pose proof (cf_pos (dlam e) 4 1 L).
   pose proof (lin3e302_positive.factor_pos (dP e) (dlam e) ltac:(lia)).
   unfold W1. apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]. }
 assert (M:forall m,massG e1 W1 (dlam e1^Z.of_nat m) (x1 m)).
 { intro m. unfold massG. rewrite EL,EK. exact (lin3h42_mass.clock_mass e W x U K R HU HK m). }
 split;[exact Pos|]. split;[intros;apply M|].
 apply (mass_window e1 W1 (x1 0%nat) U1 K1 Hl Pos HK1);[|exact (Z.le_trans _ _ _ B (lin3h42_mass.born_floor e W x U K R HU HK Y Lo))|exact Pt].
 pose proof (M 0%nat) as M0. change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r in M0. exact M0.
Qed.
Theorem next_tightX ka i cl h kc jc kk a b w W x U K U1 K1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l 4 1*W) in
 (6<=ka)%nat -> (2<=i<=199+ka)%nat -> rowRect e W x U K ->
 (K1<=U1)%nat -> cfL (dlam e1) U1 K1*W1<threshold ka (S (S i)) ->
 lin3ex6_wave.carried ka (S i) W1 ->
 (12<=U)%nat -> (6<=K)%nat ->
 rowRect e1 W1 (childClock e (x 0%nat)) U1 K1.
Proof.
 intros e e1 P l W1 K6 I R HK1 Pt DW HU HK.
 assert (K3:(3<=ka)%nat) by lia.
 destruct (lin3ex6_next.widths_wide ka (S i) K6 ltac:(lia)) as (Wa & _). unfold childH in Wa.
 assert (Ch:ChD e e1) by exact (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(clear - Wa;lia)).
 assert (Lo:1<=dlo e).
 { change (1<=Z.of_N (RloG cl (PL ka (S (S i))))). unfold lin3e15_ucls.RloG. clear. lia. }
 destruct (clock_window e e1 W x U K U1 K1 R HU HK Ch
   (lin3e305_room.kap_all ka (S i) K3) Lo (low_end ka i K3) (lin3h41_four.lam_low (S (S i))) HK1 Pt)
   as (Pos & M & B).
 exact (lin3ex6_rect.carried_rect ka (S i) ucb3 (span ka (S i)) a b w W1 (childClock e (x 0%nat)) U1 K1 K6 ltac:(lia)
   (or_intror (conj (le_n_S _ _ (proj1 I)) eq_refl)) DW
   (lin3ex6_next.tower_wide ka (S i) a b w K6 ltac:(lia)) Pos M B).
Qed.
Theorem four_tightX ka w a b w' c0 x U3 K3 U5 K5 :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) 4 1*W) in
 (9<=ka)%nat -> rowRect e W x U3 K3 -> (lin3x34_cap.deepUnit c0) ->
 (K5<=U5)%nat -> cfL (lamT 3) U5 K5*W5<threshold ka 3 ->
 (12<=U3)%nat -> (6<=K3)%nat ->
 rowRect e5 W5 (childClock e (x 0%nat)) U5 K5.
Proof.
 intros e e5 P W W5 K R D0 HK5 Pt HU HK.
 assert (K3':(3<=ka)%nat) by lia. assert (K6:(6<=ka)%nat) by lia.
 assert (Ch:ChD e e5) by exact (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' K3').
 assert (Lo:1<=dlo e).
 { change (1<=lin3e40_w4.lo4K ka). unfold lin3e40_w4.lo4K,RloG. clear. lia. }
 destruct (clock_window e e5 W x U3 K3 U5 K5 R HU HK Ch
   (lin3e305_room.kap_all ka 2 K3') Lo (lin3e415_join.fifth_low P (proj1 (regA_PL ka 3 K3')))
   (lin3h41_four.lam_low 3) HK5 Pt) as (Pos & M & B).
 pose proof (lin3ex6_wave.carried_four ka c0 4 1 ltac:(lia) D0 ltac:(lia) ltac:(lia)) as DW.
 exact (lin3ex6_rect.carried_rect ka 2 lin3e40_x.ucf3A (ka+11) a b w' W5 (childClock e (x 0%nat)) U5 K5 K6 ltac:(lia)
   (or_introl (conj eq_refl eq_refl)) DW (lin3e267_class.fifth_ok ka a b w' K3') Pos M B).
Qed.
End lin3xk4_tight.

Module lin3x12_v_i40_rows.
Import Znumtheory Zpow_facts lin3h30_ladder lin3e40_l3 lin3e39_inst lin3e34_tr lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3e38_lvl lin3h32_line lin3h32_rows.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation massG := lin3h32_line.massG.
Local Notation threshold := lin3e304_many.threshold.
Local Opaque lam3 kap3K.
Local Notation BL ka := (lin3h68_price.basePriceL true ka).
Local Notation e2 ka := (d3K ka 17 17 0).
Theorem two_rectU ka U K : (5<=ka)%nat ->
 (forall u, (u<=U)%nat -> RL ka (lin3e549_bounds.callDate u)) -> (K<=U)%nat ->
 cfL lam3 U K*BL ka<threshold ka 1 ->
 rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U K.
Proof.
 intros K5 Lim HK Pt. assert (K3:(3<=ka)%nat) by lia.
 assert (Min:forall u, (u<=U)%nat -> vL lam3 (kap3K ka) (am ka u)=lam3^Z.of_nat u*BL ka).
 { intros u Hu. exact (lin3h70_link.amount_price true ka u K5 (Lim u Hu)). }
 assert (Lo:lo3K ka<=am ka 0).
 { exact (proj1 (@lin3h20_adm.amount_band true ka K5 (lin3h17_limit.origin_five ka 24 K5 ltac:(lia)))). }
 pose proof (Min 0%nat ltac:(lia)) as M0. change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0.
 assert (HW:0<=W2 ka).
 { rewrite lin3h87_two.unit_two,<-M0. pose proof (lin3e252_range.kap3_positive ka K3). pose proof lam3_four.
   unfold lo3K in Lo. unfold vL. nia. }
 pose proof (lin3e42_fast.regA_PL ka 2 K3) as HR.
 split;[exact (lvg3_T ka K3)|]. split;[exact HR|].
 split;[change (4<=PL ka 2)%nat;pose proof (proj1 (proj1 HR));lia|].
 split;[exact lam3_four|]. split;[exact HW|].
 split.
 { intros u Hu. unfold massG. rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,(Min u Hu),lin3h87_two.unit_two. reflexivity. }
 split.
 - intros u k v Hk Hu Hkk M.
   apply (lin3x12_v_h87_two.two_okP ka _ v K5 (lin3x17_row.occurs_coef u k Hk)).
   + apply (proj1 (mass_bridge ka _ v)) in M. rewrite (cf_coef u k ltac:(lia)). exact M.
   + refine (lin3xk4_tight.mass_window (e2 ka) (W2 ka) (am ka 0) U K lam3_four HW HK _ Lo _ u k v Hk Hu Hkk M).
     * unfold massG. rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,lin3h87_two.unit_two,Z.mul_1_l. exact M0.
     * rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,lin3h87_two.unit_two. rewrite lin3h87_two.top_threshold in Pt. exact Pt.
 - intros u k b c d Hk Mb Mc Y0. exact (lin3x17_row.hit_two ka 17 17 0 u k b c d K5 Hk Mb Mc Y0).
Qed.
End lin3x12_v_i40_rows.

Module lin3xg2_three.
Import lin3e20_zone lin3e236_deposit Znumtheory Zpow_facts lin3e38_k2 lin3e41_tow lin3h30_ladder lin3e40_l3 lin3e39_inst lin3e514_deficit lin3e223_place
 lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3e38_lvl lin3e15_ucls lin3h32_line lin3h32_rows lin3h36_four.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation threshold := lin3e304_many.threshold.
Local Opaque kap2K lam3 kapT lamT.
Local Notation TBL ka := (lin3h70_third.thirdBaseL true ka).
Local Notation seedL ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Import lin3i40_rows.
Local Notation PL := lin3e38_lvl.PL.
Lemma lo4_floor ka : (3<=ka)%nat -> lin3e40_w4.lo4K ka<=4^Z.of_nat (upstairs ka).
Proof.
 intro K. destruct (lin3e42_fast.regA_PL ka 2 K) as ((B & _) & _).
 unfold lin3e40_w4.lo4K. change (PL ka 3) with (lin3e20_zone.Pnx (PL ka 2)). change (upstairs ka) with (PL ka 2).
 pose proof (lin3e38_lvk.p4_lin (PL ka 2) ltac:(lia)).
 unfold RloG,lin3e20_zone.Pnx. change (ub lin3e39_ncfz.ucb3) with 3%N. lia.
Qed.
Lemma third_weight ka :
 factor (dP (e2 ka)) (dlam (e2 ka))*(cfL (dlam (e2 ka)) 4 1*W2 ka)=W4 ka (coefAt 4 1).
Proof.
 rewrite lin3h87_two.e2_lam,lin3h87_two.unit_two,unit_three.
 unfold lin3h70_third.thirdBaseL,lin3e566_weight.childWeight,cfL.
 change (Z.of_nat (4-1)) with 3. change (Z.of_nat 1) with 1.
 rewrite Z.pow_1_r,<-Z.mul_assoc. reflexivity.
Qed.
Theorem three_clock12 ka w U2 K2 (U3 K3:nat) :
 (5<=ka)%nat -> rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 ->
 (12<=U2)%nat -> (6<=K2)%nat -> (K3<=U3)%nat ->
 cfL (lamT 2) U3 K3*TBL ka<threshold ka 2 ->
 rowRect (e4 ka w) (W4 ka (coefAt 4 1)) (childClock (e2 ka) (am ka 0)) U3 K3.
Proof.
 intros K R2 HU HK2 HK Pt. assert (K3':(3<=ka)%nat) by lia.
 assert (Lo:1<=dlo (e2 ka)) by (rewrite lin3h87_two.e2_low;unfold lo3K,RloG;clear;lia).
 pose proof (lin3xk4_tight.clock_window (e2 ka) (e4 ka w) (W2 ka) _ U2 K2 U3 K3 R2 HU HK2
   (ch34_K ka 17 17 0 (ka+9) (S (ka+9)) w K3') (lin3e305_room.kap_all ka 1 K3') Lo
   (lo4_floor ka K3') lam4_low HK) as Win.
 cbv zeta in Win. rewrite third_weight in Win. rewrite <-unit_three in Pt.
 destruct (Win Pt) as (Pos & M & B).
 pose proof (lin3x34_cap.deep_unit 4 1 ltac:(lia) ltac:(lia)) as D0.
 set (c0:=coefAt 4 1) in *.
 assert (P4:(4<=PL ka 3)%nat) by (change (PL ka 3) with (Pnx (front3 ka));unfold Pnx;lia).
 assert (Ms:forall c v, massG (e4 ka w) (W4 ka c0) c v ->
   vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*c0*seedL ka))).
 { intros c v V. unfold massG,W4 in V. cbn [dlam dkap e4 d4K] in V. rewrite V. apply alg4. }
 split;[exact (lin3e40_w4.lvg4_K ka K3')|]. split;[exact (lin3e42_fast.regA_PL ka 3 K3')|]. split;[exact P4|]. split;[exact lam4_low|].
 split;[exact Pos|]. split;[exact M|]. split.
 { intros u k v Hk Hu Hkk V.
   exact (lin3x34_cap.three_ok ka w (cfL (lamT 2) u k*c0) v ltac:(lia)
     (lin3x34_cap.occ_cf c0 u k D0 Hk) (Ms _ _ V) (B u k v Hk Hu Hkk V)). }
 intros u k b c d Hk Mb Mc Y0.
 apply Ms in Mb. apply Ms in Mc. cbn [dlam e4 d4K] in Mb,Mc.
 exact (lin3x34_cap.three_hit ka c0 u k b c d ltac:(lia) D0 Hk Mb Mc Y0).
Qed.
End lin3xg2_three.
