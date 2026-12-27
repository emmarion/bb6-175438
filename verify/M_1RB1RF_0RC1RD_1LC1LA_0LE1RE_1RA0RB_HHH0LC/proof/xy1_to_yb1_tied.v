(* 15 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie
 e224_to_e483_uniform e227_to_e335_child e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget
 e267_to_e581_range e272_to_h69_last e27_to_e38_up e305_to_e311_small e30_to_e40_chk e318_to_e675_turn e343_to_e695_law e38_to_e579_speed
 e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join e499_to_e512_hit
 e516_to_e715_compare e534_to_e575_words e565_to_exv_law e575_gate_to_gate e610_to_h07_all e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit
 e652_to_i37_row e674_to_i47_put e678_to_e716_rear e697_to_h22_four e714_to_x04_gap e725_space_to_space e732_to_v12_mid e734_to_x03_tape
 e741_to_v11_wordall e766_to_xt2_walk e774_to_xf2_cut e774_to_xu8_good e774_to_xy4_slot2 e775_to_xu2_fall e786_to_v10_fold ex6_to_h24_blank
 ex6u_to_i31_tower ex6u_to_xb1_scan ex6u_to_xt1_lroot ex6u_to_xt1_lscan ex6u_to_xw8_marg ex6u_to_xy2_mid exv_to_exv_rows exv_to_xy0_read
 exv_to_yb1_paid f17_to_h93_rows f56_to_xe5_cut h09_to_h50_depth h18_to_h32_touch h20_to_h30_restart h32_to_x21_row h68_to_x12_v_i40_rows
 h92_to_x75_band i03_to_zf0_contact i12_to_w12_guards i42_to_xy3_slot v20_to_xt6_lnum w27_to_xt0_tall x06_to_xy2_step x11_to_xt2_root x12_to_yb7_date
 x28_to_ya7_exit xd0_to_zg_restnum xf1_to_xz3_deep xf3_to_yb1_edge1 xf4_to_xz5_price xs7_to_xw4_visit xv4_to_ya4_high0 xw5_to_yb1_own xy4_to_xz4_num
 xy4_to_ze1_read xy9_clock_to_clock xz1_to_xz4_law.
From L3 Require lin3xz0_layer.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation lU := lin3yb1_date.lU.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation lX := lin3yb1_date.lX.
Local Notation row_carry := lin3yb1_kind.row_carry.

Module lin3xy1_kind2.
(* Row two of the line visited once more: its marker 0 at the added date is saved or gone (four_two). *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Section Kind.
Variables (n m c:nat).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Hypothesis K : 9<=ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : U 0<m.
Hypothesis CM : c<M.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let K9 : 9<=ka. Proof. clear - K. lia. Qed.
Hypothesis EC : lin3yb1_own.rootC ka=4*m+15.
Hypothesis X15 : (lin3yb1_root.rootX ka<=15*4^Z.of_nat (upperP ka))%Z.
Let Two := lin3xy1_kind.Two n m c K Lim Tp NT CM.
Let two_dt := lin3yb1_kind.two_dt n m K Tp.
Let low := lin3yb1_kind.low n m K Tp.
Let base2 := lin3yb1_kind.base2 n m K Lim.
Let Ch := lin3yb1_kind.Ch n m c K Tp NT CM.
Let val_two := lin3xy1_kind.val_two n m c K Lim Tp NT CM.
Let half := lin3yb1_kind.half n m c K NT CM.
Let zero_two := lin3xy1_kind.zero_two n m c K Lim Tp NT CM.
Lemma four_two : (valueAt d2 amK (S m) 0<=AP (dP d2))%Z \/ lin3exv_edge.spentMark d2 amK (S m).
Proof.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). pose proof (low 0 ltac:(lia)) as L49.
 exact (lin3yb1_four.two_spent ka m d2 amK _ K7 EC (proj1 Two) El Ek Ep base2 (lin3x12_line.line_two ka K7) ltac:(lia) X15).
Qed.
End Kind.
End lin3xy1_kind2.

Module lin3xy2_low.
(* Row two under the low root (cut remainder 3, first date unpaid and low): the root visits row two once more. M is the word before that visit, M1 the
   word after it. *)
Import Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3h07_all lin3e93_sweep lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist
 lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin lin3h15_e505_clock lin3e288_reserve lin3e505_clock lin3e525_tick lin3h15_e505_step
 lin3h15_e505_pay lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h36_four lin3h51_adm
 lin3h40_route lin3e15_ucls lin3b2_rle lin3xf3_root.
Local Open Scope nat_scope.
Local Notation walks := lin3e672_lean.walks.
Local Opaque lin3e227_relay.balanceAt.
Definition visitedMap (P:nat) (x:Z) (M M1:list run->list run) : Prop := forall X,exists w T,walks P x [] (M X) w T /\ runsZ P w T=M1 X.
End lin3xy2_low.

Module lin3xy2_rows.
(* One row of the line for the reading, when any row may carry and any row may lean. o is the rear of a leaning row (None: an ordinary row). link_plain:
   an ordinary row that has a link has it here. *)
Import Znumtheory Zpow_facts lin3e35_kap lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate
 lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3b2_rle lin3xy2_tape lin3xy2_mid lin3xy2_step.
Local Open Scope nat_scope.
Local Notation FV := lin3f27_link.FV.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Section Rows.
(* a row for the reading: walked from any front at true deadline mm; m0 = the deadline its growth is measured at *)
Definition linkM (b:bool) (d:ldat) (r:Z) (u m0 mm:nat) v o (f:lin3f27_link.front->lin3f27_link.front) : Prop := forall mg fr lo hi,(1<=mg)%Z -> (b=true -> fr<>FV) -> rowGrow d r u m0+4<=lin3e714_train.limit (dP d) ->
 Z.to_nat (mg+1-536870912)+(Pnx (dP d)+39)<=lo -> hi+rowGrow d r u mm+4<=lin3e714_train.limit (dP d) ->
 lin3xv4_link.walkB mg (dP d) (fr,3) (f fr,3) lo hi (rowGrow d r u mm) 1 (runM d r u mm v o).
Theorem link_plain b d r u m0 mm v f : lin3yb1_crows.linkC b d r u m0 mm v f -> Pnx (dP d)+39+rowGrow d r u mm+4<=lin3e714_train.limit (dP d) -> linkM b d r u m0 mm v None f.
Proof.
 intros H W mg fr lo hi M1 Nf G Lo Hi q s Q St.
 assert (A:lin3xt0_tall.linksAt mg (dP d) (fr,3) [(d,r,u,mm,v)] [(f fr,3)]).
 { cbn [lin3xt0_tall.linksAt]. split;[reflexivity|]. split;[|exact I]. apply lin3xt0_lkind.link_of;[exact W|exact (H mg fr M1 Nf G)]. }
 pose proof (lin3xt0_tall.links_ok [(d,r,u,mm,v)] [(f fr,3)] mg (dP d) (fr,3) lo hi A Lo ltac:(cbn [lin3f27_fold.rowsGrow];rewrite Nat.add_0_r;exact Hi)) as L.
 destruct (L q s Q St) as (ob & len & e & q' & Run & Mt & A1 & A2 & _ & Dn). cbn [length] in *. exists ob,len,e,q'. split;[exact Run|]. split;[exact Mt|]. split;[exact A1|]. split;[|exact Dn].
 cbn [lin3f27_fold.rowsGrow] in A2. rewrite Nat.add_0_r in A2. exact A2.
Qed.

End Rows.
End lin3xy2_rows.

Module lin3xy2_lean.
(* One leaning row of the line, from the row's rectangle (section hypotheses as lin3xy1_cone.One).
   lean_kind  : price above AP up to 10.66 X, odd date, or even date from 8.67 X on.  strip_kind : even date, 8 X + 11 P + 95 up to the strip limit.  train_kind : even date above it, deep fall.
   Each gives the row end (register), one visit more, the walk at the deadline D0, and the walk at S D0 (the row below carries, or row two under the low root).
   No bound on the date but Big (from the row's size). *)
(* two markers are left below AP the visit before marker 0 goes *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape
 lin3xy2_rows.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation rD := lin3xu0_row.rD.
Lemma two_marks d r m : 5<=m -> (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z -> spentMark d r m -> 1<wideMarker d r (m-1).
Proof.
 intros M5 Au (_ & _ & A & B). unfold lin3e659_bound.wideMarker.
 destruct (lin3e653_find.boundary_spec (fun i=>(valueAt d r (m-1) i<=?AP (dP d))%Z) ((m-1)/2)) as (_ & G & _).
 assert (H2:2<=(m-1)/2) by (apply (Nat.div_le_lower_bound (m-1) 2 2);lia). cbv beta in G.
 set (w:=lin3e653_find.boundary_at (fun i=>(valueAt d r (m-1) i<=?AP (dP d))%Z) ((m-1)/2)) in *.
 destruct (le_lt_dec w 1) as [L|L];[exfalso|exact L]. destruct G as [G|G];[lia|]. destruct w as [|[|w]];[| |lia];apply Z.leb_gt in G;lia.
Qed.
(* the train's price window, any size and price (lin3xw4b_row.trainPrice) *)
Definition trainAt (P:nat) (y:Z) : Prop := (512*lin3e774_residue.scale P<15*lin3e772_index.chargeAt P y)%Z /\ (100*y<867*4^Z.of_nat P)%Z /\ lin3xv9_deep.deepFall P y.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Hypothesis K : 9<=ka.
Hypothesis I : i+4<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Q : q<=3.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma u13 : 13<=u. Proof. exact (proj1 Big). Qed.
Lemma P4 : dP d mod 4=0. Proof. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma Rs : forall v,((dlam d*v+dkap d) mod 4=3)%Z. Proof. intro v. rewrite El,Ek. exact (lin3e735_plain.tier_residue ka (S i) (PeanoNat.Nat.lt_le_incl _ _ K7) v). Qed.
Lemma Vi : lin3e664_prefix.viable d r. Proof. exact (lin3i37_row.rect_viable _ _ _ _ _ R). Qed.
Lemma Pl : lin3e725_tag.plainRow d r. Proof. exact (conj Vi (conj P4 Rs)). Qed.
Lemma RA : lin3e42_fast.RegA P. Proof. exact (proj1 (proj2 R)). Qed.
Lemma Mk : lin3e695_turn.markedFrom d r u.
Proof. exact (lin3i37_row.marked_age d r u (S i) (proj1 Vi) Co El (lin3yb7_ready.date_age ka d (S i) u Dh Big)). Qed.
Lemma Du : lin3e665_align.durable d r u. Proof. exact (lin3i37_row.durable_marked d r u (proj1 Vi) (proj1 Li) Mk). Qed.
Lemma rdy m : lin3e729_row.readyRow d r (S i) u m.
Proof. intros _. exact (conj Vi (conj El (conj Ra (conj Du (conj Li Mk))))). Qed.
Lemma early a : 1<=a<u -> lin3e722_price.earlyPrice P (rowPrice d r a).
Proof.
 intro A. assert (E:a<=8+4*h+q) by (unfold thirdDate in A;clear - A;lia).
 exact (lin3i41_prices.rect_early d W xs _ _ R Rs P4 a (proj1 A) E (Nat.Div0.div_le_mono _ _ 2 E)).
Qed.
Lemma Cl : lin3f56_lean.clearOK d r (S u).
Proof. refine (proj1 (lin3yb7_ready.date_lean d r ka (S i) (S u) K7 _ Ep El Ek Pl Ra (lin3yb7_ready.date_up ka (S i) u (S u) (le_S _ _ (le_n _)) Big))). clear - I. lia. Qed.
Lemma Kp0 : (0<=dkap d)%Z. Proof. rewrite Ek. exact (lin3e305_room.kap_all ka (S i) ltac:(clear - K;lia)). Qed.
Lemma sizes : (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P /\ (976<=P)%nat)%Z.
Proof.
 pose proof (proj1 RA) as Rz. pose proof (proj1 Rz) as B. split;[exact (lin3h78_wide.ap_form _ Rz)|]. split;[exact (lin3w11_rows.size_pow _ B)|]. clear - B. unfold lin3e38_sz.RegSz in *. lia.
Qed.
Lemma mark_pos m : 5<=m -> (valueAt d r (m-1) 0<=AP P)%Z -> 0<wideMarker d r (m-1).
Proof. intros M H. exact (lin3i43_root.pos_wide d r (m-1) ltac:(clear - M;lia) H). Qed.
(* the price of a leaning row *)
Hypothesis Ab : (AP P<y)%Z.
Hypothesis Tp : (100*y<=1066*4^Z.of_nat P)%Z.
Lemma money : (dM d<y)%Z. Proof. pose proof sizes as (A & B & _). pose proof Mny as C. pose proof Ab as D. clear - A B C D. lia. Qed.
Lemma low_toll : (AP P<y<tollL P)%Z.
Proof. split;[exact Ab|]. pose proof (lin3h78_wide.toll_form _ (proj1 RA)) as T. pose proof sizes as (A & B & _). pose proof Tp as C. clear - A B C T. lia. Qed.
Lemma keep_u o : keepM d r u pm (Some o).
Proof.
 split;[exact Upm|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|]. exact (lin3e766_growth.restart_visits d r (S i) u Vi El Ra Du Mk money).
Qed.
Lemma ends o : turnsTo d r u o -> forall v,endM d r h u pm v (Some o).
Proof. intros T v. exact (turn_end d r h q pm v o Q (lin3xy1_one.fund_rect d r W xs h q _ R (lin3xy1_orbit.half2 _ _) eq_refl Q) (keep_u o) T). Qed.
Lemma rok1 mg : (1<=mg)%Z -> lin3f10_guard.rOK mg /\ lin3f10_guard.rOK (mg+1). Proof. unfold lin3f10_guard.rOK. clear. lia. Qed.
Lemma floor_low mg lo : Z.to_nat (mg+1-536870912)+(Pnx P+39)<=lo -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo. Proof. clear. lia. Qed.
(* What a leaning row gives: far = the walk one visit past the deadline is available *)
Definition leanGives (o:list run->list run) (fo:lin3f27_link.front) (far:Prop) : Prop := forall v,
 endM d r h u pm v (Some o) /\ keepM d r u pm (Some o) /\ linkM false d r u D0 D0 v (Some o) (fun _=>fo) /\ (far -> linkM true d r u D0 (S D0) v (Some o) (fun _=>fo)).
(* The strip law and the train law, for even dates below 8.67 X. The deck has the width and the residue of rD ka i. *)
Definition stripRear (e:nat) : list run->list run := fun T=>lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.highBack P0 e) d y (returnFields d r u) T.
Definition trainRear : list run->list run := fun T=>lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.leanBack P0 (P0/2-1)) d y (returnFields d r u) T.
Section Even.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Fc : dc d=dc (rD ka i).
Hypothesis Ev : u mod 2=0.
Lemma wind : lin3xu2_seed.windowed P (dh d) y.
Proof.
 pose proof (Mk u (u/2) (le_n _) (le_n _)) as X. change (valueAt d r u (u/2)) with y in X. rewrite Fh,Fc in X.
 pose proof (lin3xw4_res.row_windowed ka i y (PeanoNat.Nat.lt_le_incl _ _ K7) I X) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i (PeanoNat.Nat.lt_le_incl _ _ K7) I),<-Ep in H. exact H.
Qed.
Lemma scales : 2<=dh d /\ 3*dh d+4<=P.
Proof. pose proof (lin3xw4_row.row_scale ka i (PeanoNat.Nat.lt_le_incl _ _ K7) I) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i (PeanoNat.Nat.lt_le_incl _ _ K7) I),<-Ep in H. exact H. Qed.
Lemma halfP : 1<=P/2 /\ 2*(P/2)<=P /\ P<=2*(P/2)+1.
Proof.
 pose proof (proj1 (proj1 RA)) as B. split;[apply Nat.div_le_lower_bound;[discriminate|clear - B;lia]|]. pose proof (Nat.div_mod_eq P 2) as A. pose proof (Nat.mod_upper_bound P 2 ltac:(discriminate)) as C. clear - A C. lia.
Qed.
Theorem strip_kind : (8*4^Z.of_nat P+11*Z.of_nat P+95<=y)%Z -> lin3xw4_row.underLimit P y -> exists e,leanGives (stripRear e) (lin3xw4_link.deepFront u) (valueAt d r D0 0<=AP P)%Z.
Proof.
 intros Lo Hi. pose proof (proj1 RA) as Rz. destruct (lin3xw4_row.strip_find P y Rz Lo Hi) as (e & N2 & On). exists e. destruct scales as (H2 & H3). destruct halfP as (_ & H4 & H5). pose proof u13 as U13.
 assert (N1:dh d+S e<P) by (clear - H3 H4 N2;lia).
 assert (Dt:forall m,S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xw4_link.deepDate d r u m (S i) e).
 { intros m Hm Z0. unfold lin3xw4_link.deepDate. cbv zeta.
   split;[exact RA|]. split;[exact Pl|]. split;[exact Kp0|]. split;[exact (rdy m)|]. split;[exact Hm|]. split;[clear - U13;lia|]. split;[exact money|]. split;[exact Ab|]. split;[exact Tp|]. split.
   - split;[exact Ev|]. split;[|split;[exact On|split;[exact H2|split;[exact N1|split;[exact N2|exact wind]]]]].
     apply lin3xw4_row.landing_of;[exact Rz|exact Lo|]. pose proof sizes as (_ & Sp & _). unfold lin3xw4_row.underLimit,lin3e772_index.chargeAt in Hi.
     assert (S0:(0<lin3e774_residue.scale (P-P/2))%Z) by (unfold lin3e774_residue.scale;apply Z.pow_pos_nonneg;clear;lia). change (lin3e774_residue.scale P) with (4^Z.of_nat P)%Z in Hi. clear - Hi S0 Sp. lia.
   - split;[exact (mark_pos m ltac:(clear - Hm U13;lia) Z0)|]. split;[exact early|exact Cl]. }
 assert (Lt:S u<D0) by (pose proof Pm as X;pose proof Upm as Y;clear - X Y;lia). pose proof (Dt D0 Lt Zero) as H.
 assert (Tn:turnsTo d r u (stripRear e)).
 { intros T z j G a b _ EF. unfold stripRear. pose proof (lin3xw4_link.old_intact d r u D0 (S i) e H) as Old.
   destruct (lin3xw4_link.slot_deep d r u D0 (S i) e H) as (js & g & b' & F & Fee & _). pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & _) & _).
   rewrite EF in F. injection F as -> -> -> ->. rewrite EF.
   refine (lin3xw4_visit.deep_turn d r u Vi Ra ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Ld (fun P0=>lin3xu2_row.highBack P0 e) js g b' T _ Fee).
   exact (lin3xw4_visit.strip_walk d r u Vi Ra Du Li Mk Old ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Ld H2 e N1 wind On). }
 intro v. split;[exact (ends _ Tn v)|]. split;[exact (keep_u _)|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (rok1 mg Mg) as (R0 & R1). exact (lin3xw4_link.deep_walk d r u D0 (S i) e H mg fr lo hi R0 R1 (floor_low mg lo L1) L2).
 - intros Z1 mg fr lo hi Mg _ _ L1 L2. destruct (rok1 mg Mg) as (R0 & R1).
   refine (lin3xw4_link.deep_walk d r u (S D0) (S i) e (Dt (S D0) ltac:(clear - Lt;lia) _) mg fr lo hi R0 R1 (floor_low mg lo L1) L2). replace (S D0-1) with D0 by (clear;lia). exact Z1.
Qed.
Theorem train_kind : trainAt P y -> leanGives trainRear (lin3xw4b_link.trainFront u) (valueAt d r D0 0<=AP P)%Z.
Proof.
 intros (Hi & Lo & Dp). pose proof (proj1 RA) as Rz. destruct scales as (H2 & H3). destruct halfP as (H1 & H4 & H5). pose proof u13 as U13. pose proof sizes as (Apf & Sp & _).
 assert (Hy:(512*4^Z.of_nat P<15*(12*Z.of_nat P+16+4*y))%Z) by exact Hi.
 assert (Dt:forall m,S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xw4b_link.trainDate d r u m (S i)).
 { intros m Hm Z0. unfold lin3xw4b_link.trainDate. cbv zeta.
   split;[exact RA|]. split;[exact Pl|]. split;[exact Kp0|]. split;[exact (rdy m)|]. split;[exact Hm|]. split;[clear - U13;lia|]. split;[exact money|]. split;[exact Ab|]. split;[exact Tp|]. split.
   - split;[exact Ev|]. split;[apply lin3xw4_row.landing_of;[exact Rz|clear - Hy Sp;lia|clear - Lo;lia]|].
     split;[exact Hi|]. split;[exact H2|]. split;[clear - H3 H4;lia|]. split;[clear - Lo;lia|]. split;[exact Dp|exact wind].
   - split;[exact (mark_pos m ltac:(clear - Hm U13;lia) Z0)|]. split;[exact early|exact Cl]. }
 assert (Lt:S u<D0) by (pose proof Pm as X;pose proof Upm as Y;clear - X Y;lia). pose proof (Dt D0 Lt Zero) as H.
 assert (Tn:turnsTo d r u trainRear).
 { intros T z j G a b _ EF. unfold trainRear. pose proof (lin3xw4b_link.old_intact d r u D0 (S i) H) as Old.
   destruct (lin3xw4b_link.slot_train d r u D0 (S i) H) as (js & g & b' & F & Fee & _). pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & _) & _).
   destruct (lin3xw4b_link.high_slot d r u D0 (S i) H) as (a1 & b1 & G1 & Sl).
   pose proof (lin3xv9_deep.deep_numbers P (dh d) y a1 b1 G1 (proj1 RA) P4 H2 ltac:(clear - H3 H4;lia) (lin3xu9_cast.fam_windowed P (dh d) y wind) Sl Hi ltac:(change (lin3e774_residue.scale P) with (4^Z.of_nat P)%Z;clear - Apf Sp Lo Ab;lia) Dp) as Nm.
   rewrite EF in F. injection F as -> -> -> ->. rewrite EF.
   refine (lin3xw4_visit.deep_turn d r u Vi Ra ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Ld (fun P0=>lin3xu2_row.leanBack P0 (P0/2-1)) js g b' T _ Fee).
   refine (lin3xw4_visit.train_walk d r u Vi Ra Du Li Mk Old ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Ld H2 (P/2-1) ltac:(clear - H1 H3 H4;lia) wind Hi _).
   change (valueAt d r u (u/2)) with y. destruct (lin3xu2_core.cascadeH P (P/2-1) y) as [ws [[[q0 e] T0] v0]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))). }
 intro v. split;[exact (ends _ Tn v)|]. split;[exact (keep_u _)|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (rok1 mg Mg) as (R0 & R1). exact (lin3xw4b_link.train_link d r u D0 (S i) H mg fr lo hi R0 R1 (floor_low mg lo L1) L2).
 - intros Z1 mg fr lo hi Mg _ _ L1 L2. destruct (rok1 mg Mg) as (R0 & R1).
   refine (lin3xw4b_link.train_link d r u (S D0) (S i) (Dt (S D0) ltac:(clear - Lt;lia) _) mg fr lo hi R0 R1 (floor_low mg lo L1) L2). replace (S D0-1) with D0 by (clear;lia). exact Z1.
Qed.
End Even.
(* The lean law. *)
Definition leanRear : list run->list run := fun T=>lin3xv4_visit.leanSlot d y (returnFields d r u) T.
Hypothesis Even1 : u mod 2=0 -> (867*4^Z.of_nat P<=100*y)%Z.
Lemma lean_date m : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xv4_link.leanDate d r u m (S i).
Proof.
 intros Hm Z0. unfold lin3xv4_link.leanDate. cbv zeta. pose proof u13 as U13.
 split;[exact RA|]. split;[exact Pl|]. split;[exact Kp0|]. split;[exact (rdy m)|]. split;[exact Hm|]. split;[clear - U13;lia|].
 split;[exact money|]. split;[exact Ab|]. split;[exact Tp|]. split;[exact Even1|]. split;[exact (mark_pos m ltac:(clear - Hm U13;lia) Z0)|]. split;[exact early|exact Cl].
Qed.
Lemma lean_turns : turnsTo d r u leanRear.
Proof.
 intros T z j G a b Rt EF. unfold leanRear. rewrite EF. pose proof Rt as (Pres & View & Tail). rewrite EF in View.
 pose proof (lin3e732_parent.clock_keep d r u z T Pres) as Old. pose proof u13 as U13.
 assert (Room:lin3xv4_visit.lean_room P y G).
 { destruct (Nat.eq_dec (u mod 2) 0) as [E|O].
   - right. destruct (lin3xv4_link.even_over d r u D0 (S i) (lean_date D0 ltac:(pose proof Pm as X;pose proof Upm as Y;clear - X Y;lia) Zero) E) as (B & Ov). split;[|exact (conj B Ov)].
     destruct (lin3xw4_visit.even_slot d r u ltac:(clear - U13;lia) E) as (js & g & b' & E'). rewrite E' in EF. injection EF as _ <- _ _. reflexivity.
   - left. assert (O1:u mod 2=1) by (pose proof (Nat.mod_upper_bound u 2 ltac:(clear;lia)) as X;clear - X O;lia).
     destruct (lin3e766_view.odd_base d r u ltac:(clear - U13;lia) O1) as (j1 & G1 & b1 & E1). rewrite E1 in EF. injection EF as _ _ <- _.
     destruct (lin3e766_turn.spare_room _ _ _ _ _ _ _ Vi Pres View) as [Mn Rm]. split;[exact Mn|clear - Rm;lia]. }
 exact (lin3xv4_visit.lean_turn d r u j G a b T Vi Ra Du Li Mk (proj1 Old) Room low_toll).
Qed.
Theorem lean_kind : leanGives leanRear (lin3xv4_link.leanFront u) ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 intro v. assert (Lt:S u<D0) by (pose proof Pm as X;pose proof Upm as Y;clear - X Y;lia). pose proof (lean_date D0 Lt Zero) as H. pose proof u13 as U13.
 split;[exact (ends _ lean_turns v)|]. split;[exact (keep_u _)|]. split.
 - intros mg fr lo hi Mg _ _ Lo Hi. destruct (rok1 mg Mg) as (R0 & R1).
   exact (lin3xv4_link.lean_walk d r u D0 (S i) H mg fr lo hi R0 R1 (floor_low mg lo Lo) Hi).
 - intros [Z1|Sp] mg fr lo hi Mg Nf _ Lo Hi;destruct (rok1 mg Mg) as (R0 & R1).
   + refine (lin3xv4_link.lean_walk d r u (S D0) (S i) (lean_date (S D0) ltac:(clear - Lt;lia) _) mg fr lo hi R0 R1 (floor_low mg lo Lo) Hi).
     replace (S D0-1) with D0 by (clear;lia). exact Z1.
   + assert (Au:(11*4^Z.of_nat P<=2*AP P)%Z) by (rewrite Ep;exact (lin3yb1_four.room_ap ka i K7)).
     refine (lin3xy0_link.lean_gone d r u D0 (S i) H Sp (two_marks d r D0 ltac:(clear - Lt U13;lia) Au Sp) _ mg fr lo hi R0 R1 (Nf eq_refl) (floor_low mg lo Lo) Hi).
     pose proof (lin3e766_growth.restart_visits d r (S i) u Vi El Ra Du Mk money (D0-S u)) as (_ & _ & _ & Dg & _).
     replace (S u+(D0-S u)) with D0 in Dg by (clear - Lt;lia). exact Dg.
Qed.
End One.
End lin3xy2_lean.

Module lin3xy2_win.
(* One row alone fits its window, from the date bounds and the growth sum only: win_row, win_two. *)
Import Znumtheory Zpow_facts lin3e35_kap lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate
 lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3b2_rle lin3xy2_tape lin3xy2_mid lin3xy2_step.
Local Open Scope nat_scope.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Section Win.
Variables (n M m h2x q2:nat) (Hf qf:nat->nat) (u2:nat) (uu:nat->nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka.
Hypothesis EM : ka=M+6.
Hypothesis K2 : dt2 h2x q2<=u2<m.
Hypothesis Kd : forall j,j<=M -> dt Hf qf j<=uu j<=Mj j.
Local Notation Mz j := (Z.of_nat (Mj j)+1)%Z.
Lemma grow_later d r u v mm : u<=v<=mm -> (Z.of_nat (rowGrow d r v mm)<=growB (Z.of_nat u) (Z.of_nat mm) (Z.of_nat (dP d)))%Z.
Proof.
 intros (A & B). refine (Z.le_trans _ _ _ (lin3xg2_free.grow_one d r v mm B) _). unfold growB.
 pose proof (Z.mul_le_mono_nonneg_r (Z.of_nat mm-Z.of_nat v) (Z.of_nat mm-Z.of_nat u) (Z.of_nat (dP d)+3) ltac:(clear;lia) ltac:(clear - A;lia)) as X. clear - X A. lia.
Qed.
Lemma grow_dead d r u v mm m1 : u<=v<=mm -> mm<=m1 -> (Z.of_nat (rowGrow d r v mm)<=growB (Z.of_nat u) (Z.of_nat m1) (Z.of_nat (dP d)))%Z.
Proof.
 intros A B. refine (Z.le_trans _ _ _ (grow_later d r u v mm A) _). unfold growB.
 pose proof (Z.mul_le_mono_nonneg_r (Z.of_nat mm-Z.of_nat u) (Z.of_nat m1-Z.of_nat u) (Z.of_nat (dP d)+3) ltac:(clear;lia) ltac:(clear - B;lia)) as X. clear - X B. lia.
Qed.
Lemma grow_one i mm : i<=M -> uu i<=mm<=S (Mj i) -> (Z.of_nat (rowGrow (ds i) (bT i) (uu i) mm)<=growB (Z.of_nat (dt Hf qf i)) (Mz i) (sizeZ (Z.of_nat (P0K ka)) (S i)))%Z.
Proof.
 intros I H. rewrite <-(lin3xg2_free.size_row n M K EM i ltac:(clear - I EM K;lia)). replace (Mz i) with (Z.of_nat (S (Mj i))) by (clear;lia).
 exact (grow_dead _ _ _ _ _ _ (conj (proj1 (Kd i I)) (proj1 H)) (proj2 H)).
Qed.
Lemma growB_pos u v P : (0<=u<=v -> 0<=P -> 0<=growB u v P)%Z.
Proof. intros H P0. unfold growB. pose proof (Z.mul_nonneg_nonneg (v-u) (P+3) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma sizeZ_pos X i : (0<=X -> 0<=sizeZ X i)%Z.
Proof. intro H. induction i as [|i IH];cbn [sizeZ];lia. Qed.
Lemma grow_in a : forall i j, i<=j<i+a -> i+a<=S M ->
 (growB (Z.of_nat (dt Hf qf j)) (Mz j) (sizeZ (Z.of_nat (P0K ka)) (S j))<=growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) i a)%Z.
Proof.
 assert (Ps:forall j,j<=M -> (0<=growB (Z.of_nat (dt Hf qf j)) (Mz j) (sizeZ (Z.of_nat (P0K ka)) (S j)))%Z).
 { intros j J. apply growB_pos;[|apply sizeZ_pos;lia]. pose proof (Kd j J) as D. clear - D. lia. }
 assert (Pt:forall a i,i+a<=S M -> (0<=growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) i a)%Z).
 { intro b. induction b as [|b IH];intros i I;[apply Z.le_refl|cbn [growS]]. pose proof (Ps i ltac:(clear - I;lia)). specialize (IH (S i) ltac:(clear - I;lia)). lia. }
 induction a as [|a IH];intros i j H I;[exfalso;clear - H;lia|]. cbn [growS]. destruct (Nat.eq_dec i j) as [->|N].
 - specialize (Pt a (S j) ltac:(clear - I;lia)). lia.
 - specialize (IH (S i) j ltac:(clear - H N;lia) ltac:(clear - I;lia)). pose proof (Ps i ltac:(clear - I;lia)). lia.
Qed.
Lemma grow_two m1 : u2<=m1<=S (S m) -> (Z.of_nat (rowGrow d2 amK u2 m1)<=growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0))%Z.
Proof.
 intros (H1 & H2). destruct K2 as (D1 & D2). pose proof (grow_dead d2 amK (dt2 h2x q2) u2 m1 (S (S m)) (conj D1 H1) H2) as B. rewrite (lin3xg2_free.size_two n M K EM) in B.
 replace (Z.of_nat m+2)%Z with (Z.of_nat (S (S m))) by (clear;lia). exact B.
Qed.
Local Notation T := (dP (lin3e584_row.profile (level n) M)).
Variables CR QE : nat.
Local Notation rootG := (rowGrow (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE)).
Hypothesis Late : CR<S QE.
Hypothesis Gz : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j).
Lemma window d g : up<=dP d -> Pnx (dP d)<=T -> g+rootG<=8*T -> Pnx (dP d)+39+g+4<=lin3e714_train.limit (dP d).
Proof.
 intros A B Gr. assert (EZ:exists z,M=S z) by (exists (M-1);clear - EM K;lia). destruct EZ as (z & EZ).
 pose proof (lin3w03_size.limit_up ka z ltac:(clear - EM EZ;lia)) as L. rewrite <-EZ in L. pose proof (lin3i49_form.limit_mono up (dP d) A) as Lm.
 pose proof (lin3xg2_free.up_z n) as U.
 revert L Lm Gr B U A. generalize (lin3e714_train.limit up) (lin3e714_train.limit (dP d)) rootG T up (P0K ka).
 unfold Pnx. generalize (dP d). clear. intros. lia.
Qed.
Lemma sum_one g s2 : (Z.of_nat g<=growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0))%Z \/ s2<=M /\ (Z.of_nat g<=growB (Z.of_nat (dt Hf qf s2)) (Mz s2) (sizeZ (Z.of_nat (P0K ka)) (S s2)))%Z -> g+rootG<=8*T.
Proof.
 intro H. apply Nat2Z.inj_le. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,(lin3xg2_free.top_row n M),(lin3xg2_free.size_row n M K EM (S M) ltac:(clear - EM K;lia)).
 pose proof (Z.le_trans _ _ _ (Nat2Z.is_nonneg _) (grow_two (S m) ltac:(pose proof K2 as D;clear - D;lia))) as B.
 assert (A0:(0<=growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) 0 (S M))%Z).
 { refine (Z.le_trans _ _ _ _ (grow_in (S M) 0 0 ltac:(clear;lia) (le_n _))). apply growB_pos;[|apply sizeZ_pos;lia]. pose proof (Kd 0 ltac:(clear;lia)) as D. clear - D. lia. }
 assert (H':(Z.of_nat g<=growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0)+growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) 0 (S M))%Z).
 { destruct H as [H|(H1 & H)];[lia|]. pose proof (grow_in (S M) 0 s2 ltac:(clear - H1;lia) (le_n _)). lia. }
 pose proof (lin3xg2_free.grow_one (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE) (Nat.lt_le_incl _ _ Late)) as C.
 change (dP (lin3e257_measured.lowD (level n) 3)) with up in C. rewrite lin3xg2_free.up_z in C.
 pose proof Gz as G. unfold lin3xf3_ofree.growthO in G. rewrite Nat2Z.inj_succ,<-Z.add_1_r in C.
 change (Z.of_nat 8) with 8%Z. revert H' C G. generalize rootG. intro g'.
 generalize (growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) 0 (S M)). intro s.
 generalize (growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0)). intro b'.
 generalize (growB (Z.of_nat CR) (Z.of_nat QE+1) (8*Z.of_nat (P0K ka)+16)) (sizeZ (Z.of_nat (P0K ka)) (S (S M))). clear. intros. lia.
Qed.
Lemma win_row j mm : j<=M -> uu j<=mm<=S (Mj j) -> Pnx (dP (ds j))+39+rowGrow (ds j) (bT j) (uu j) mm+4<=lin3e714_train.limit (dP (ds j)).
Proof.
 intros J H. apply window;[exact (lin3xg2_free.low_row n K j ltac:(clear - J EM K;lia))|exact (lin3xg2_free.high_row n M K EM (M-j) j ltac:(clear - J;lia))|].
 apply (sum_one _ j). right. split;[exact J|exact (grow_one j mm J H)].
Qed.
Lemma win_two mm : u2<=mm<=S (S m) -> Pnx (dP d2)+39+rowGrow d2 amK u2 mm+4<=lin3e714_train.limit (dP d2).
Proof.
 intro H. apply window.
 - rewrite <-(lin3xg2_orbit.below_two n). unfold Pnx. generalize up. clear. intros. lia.
 - rewrite <-(proj1 (lin3xg2_orbit.chain_two n K) : dP (ds 0)=Pnx (dP d2)). pose proof (lin3xg2_free.high_row n M K EM M 0 eq_refl) as X. unfold Pnx in X. clear - X. lia.
 - apply (sum_one _ 0). left. exact (grow_two mm H).
Qed.
End Win.
End lin3xy2_win.

Module lin3yb1_one.
(* The word above rows two and three
   ready_two, ready_three : the test above up to 23/8 for rows two and three (lin3x17_hit.hitO; lin3x34_four.frozen_four). *)
(* The word above rows two and three: tests up to 23/8 *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Local Open Scope nat_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Theorem ready_two k h d b c x : 7<=k -> dlam d=lin3e39_inst.lam3 -> dkap d=lin3e39_inst.kap3K k -> dP d=lin3e514_deficit.upstairs k -> let W:=lin3h32_rows.W2 k in
 lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
 (0<=lin3e229_hit.hitY (dP d) b c x)%Z -> (8*lin3e229_hit.hitY (dP d) b c x+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c x).
Proof.
 intros K El Ek Ep W Mb Mc Y0 Y1. unfold lin3h32_line.massG in Mb,Mc. rewrite El,Ek in Mb,Mc. rewrite Ep in *. assert (A:3*(5+2*h)<=2*(10+4*h)+2) by lia. revert Mb Mc A Y0 Y1. unfold W. generalize (10+4*h) (5+2*h). intros u a Mb Mc A Y0 Y1.
 destruct (lin3x17_hit.hitO k u a b c x ltac:(lia) A Mb Mc Y0) as (j & Wn). unfold lin3e534_size.extent in Wn. exact (lin3x71_child.root_room _ j j 0 _ Y0 Y1 Wn).
Qed.
Theorem ready_three k h d b c x : 7<=k -> dlam d=lamT 2 -> dkap d=kapT k 2 -> dP d=PL k 3 -> let W:=lin3h36_four.W4 k (lin3h30_ladder.coefAt 4 1) in
 lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
 (0<=lin3e229_hit.hitY (dP d) b c x)%Z -> (8*lin3e229_hit.hitY (dP d) b c x+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c x).
Proof.
 intros K El Ek Ep W Mb Mc Y0 Y1. unfold lin3h32_line.massG in Mb,Mc. rewrite El,Ek in Mb,Mc. rewrite Ep in *. apply lin3e769_ready.room_ready;[exact Y0|exact Y1|].
 set (u:=10+4*h) in *. set (a:=5+2*h) in *.
 assert (F:forall w y,a<=w -> lin3e27_geo.vL (lamT 2) (kapT k 2) y=(lin3h32_line.cfL (lamT 2) w a*W)%Z -> lin3e27_geo.vL (lamT 2) (kapT k 2) y=lin3x34_four.massF k (3+2*(w-a)) (1+2*(w-a)) a).
 { intros w y A E. apply lin3x34_cap.mass_three. replace (3+2*(w-a)) with (4-1+2*(w-a)) by lia. rewrite <-(lin3x34_cap.coef_three 4 1 w a ltac:(lia) A). rewrite E. unfold W,lin3h36_four.W4.
   generalize (lin3h32_line.cfL (lamT 2) w a) (lin3h30_ladder.coefAt 4 1). intros. ring. }
 pose proof (F u b ltac:(unfold u,a;lia) Mb) as Fb. pose proof (F (S u) c ltac:(unfold u,a;lia) Mc) as Fc.
 replace (3+2*(S u-a)) with (3+2*(u-a)+2) in Fc by (unfold u,a;lia). replace (1+2*(S u-a)) with (1+2*(u-a)+2) in Fc by (unfold u,a;lia).
 exact (lin3x34_four.frozen_four k (3+2*(u-a)) (1+2*(u-a)) a b c x K ltac:(unfold u,a;lia) Fb Fc Y0).
Qed.
End lin3yb1_one.

Module lin3yb1_ckind.
(* The kind of every row of the line from its date, carries included. k = level n, m = the root's last call, U = lU k m, D = lM k m, table index i: 0 =
   row two, S j = row j+3.
   The cases of a carrying row that are named apart: carry_top (contact over 11/2, or from row four on 5 or more), carry_mid (from row four on, contact
   in the window 28/15 .. 2 of lin3e774_residue.middle), carry_tied (the row above has no paid date before its deadline), carry_tall (the row above is
   paid, its marker 0 at its deadline is over AP and it has fewer than two markers to spare). Later files give each of them a law.
   next_mark : marker 0 of the row above at its deadline is saved or gone. paidN .. frontN : date, word and front of a row, chosen by the numbers. *)
(* The named cases of one row. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Local Open Scope nat_scope.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation lG := lin3yb1_date.lG.
Local Notation sl := lin3yb1_date.sl.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation bareOf := lin3yb1_carry.bareOf.
Local Notation dueOf := lin3xt3_lcut.dueOf.
Local Notation FE := lin3f27_link.FE.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Definition tallAt (k m i:nat) : Prop := (tollL (lSz k i)<=lP k i (lU k m i))%Z /\ (AP (lSz k i)<lX k i (lM k m i) 0)%Z /\ (lX k i (lU k m i) (lU k m i/2-2)<=AP (lSz k i))%Z.
Definition carry_top (k m i:nat) : Prop := row_carry k m i /\ ((11*4^Z.of_nat (lSz k i)<2*lP k i (lU k m i))%Z \/ 2<=i /\ (5*4^Z.of_nat (lSz k i)<=lP k i (lU k m i))%Z).
Definition carry_mid (k m i:nat) : Prop := row_carry k m i /\ 2<=i /\ (112*4^Z.of_nat (lSz k i)<15*chargeAt (lSz k i) (lP k i (lU k m i)))%Z /\
 (chargeAt (lSz k i) (lP k i (lU k m i))<8*4^Z.of_nat (lSz k i)+3*Z.of_nat (lSz k i)+12)%Z.
Definition carry_tied (k m i:nat) : Prop := row_carry k m i /\ lU k m (S i)=lM k m (S i).
Definition carry_tall (k m i:nat) : Prop := row_carry k m i /\ tallAt k m (S i).
Definition carryGap (k m i:nat) : Prop := carry_top k m i \/ carry_mid k m i \/ carry_tied k m i \/ carry_tall k m i.
Lemma scale_off a b c e : (a*(16336*c)=b*(16336*e) -> a*c=b*e)%Z.
Proof. intro H. apply (Z.mul_reg_l _ _ 16336 ltac:(lia)). replace (16336*(a*c))%Z with (a*(16336*c))%Z by ring. rewrite H. ring. Qed.
(* Marker 0 of the row above, from the contact of the carrying row *)
Theorem next_mark k i d r W d' r' W' t : 7<=k -> LvD d -> dlam d=lamT (S i) -> dkap d=kapT k (S i) -> dP d=PL k (S (S i)) -> lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) r=W -> (16336*W=lin3w11_mass.massR k i)%Z ->
 LvD d' -> dlam d'=lamT (S (S i)) -> dkap d'=kapT k (S (S i)) -> dP d'=PL k (S (S (S i))) -> lin3e27_geo.vL (lamT (S (S i))) (kapT k (S (S i))) r'=W' -> (16336*W'=lin3w11_mass.massR k (S i))%Z ->
 5<=t -> (valueAt d r (4*t) (2*t)<=15*4^Z.of_nat (dP d))%Z -> (valueAt d' r' (t-3) 0<=AP (dP d'))%Z \/ spentMark d' r' (t-3).
Proof.
 intros K D El Ek Ep B Ma D' El' Ek' Ep' B' Ma' T C. set (x:=valueAt d r (4*t) (2*t)) in *. set (x':=valueAt d' r' (t-3) 0) in *.
 pose proof (lin3i43_cut.mass_at d r (4*t) (2*t) D ltac:(lia)) as V. rewrite El,Ek,B in V. fold x in V.
 pose proof (lin3i43_cut.mass_at d' r' (t-3) 0 D' ltac:(lia)) as V'. rewrite El',Ek',B' in V'. fold x' in V'.
 assert (E:(16336*lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) x=lG k i (4*t) (2*t))%Z) by (rewrite V;unfold lin3yb1_date.lG;rewrite <-Ma;ring).
 assert (E':(16336*lin3e27_geo.vL (lamT (S (S i))) (kapT k (S (S i))) x'=lG k (S i) (t-3) 0)%Z) by (rewrite V';unfold lin3yb1_date.lG;rewrite <-Ma';ring).
 pose proof (lin3yb1_zero.mass_row k i t ltac:(lia)) as M0. rewrite <-E,<-E' in M0.
 assert (Lk:lin3exv_edge.linked k (S i) x x').
 { split.
   - assert (N:(0<=lG k i (4*t) (2*t))%Z) by (unfold lin3yb1_date.lG;apply Z.mul_nonneg_nonneg;[apply lin3exv_edge.gain_nn,lin3e40_w4.lamT_ge|exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k i ltac:(lia)))]). rewrite <-E in N. unfold lin3e27_geo.vL in N. lia.
   - unfold lin3e27_geo.vL in M0. exact (scale_off _ _ _ _ M0). }
 rewrite Ep in C. pose proof (lin3exv_edge.next_cap k (S i) _ _ (PeanoNat.Nat.lt_le_incl _ _ K) Lk 15 ltac:(lia) C) as Up.
 assert (X0:(0<4^Z.of_nat (PL k (S (S (S i)))))%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (V64:(valueAt d' r' (t-3) 0<=64*4^Z.of_nat (dP d'))%Z) by (fold x';rewrite Ep';lia).
 destruct (lin3yb1_four.before_dk k (S i) d' r' W' (t-3) K D' El' Ek' Ep' B' ltac:(lia) V64) as (A & A'). rewrite <-Ep' in X0.
 destruct (Z.le_gt_cases x' (AP (dP d'))) as [S0|G];[left;exact S0|right]. unfold lin3exv_edge.spentMark. fold x'. fold x' in V64. lia.
Qed.
(* The choice by the numbers *)
Definition paidN (k m i:nat) : bool := Z.leb (tollL (lSz k i)) (lP k i (lU k m i)).
Definition tieN (k m i:nat) : bool := Nat.eqb (lU k m i) (lM k m i).
Definition carryN (k m i:nat) : bool := negb (tieN k m i) && negb (paidN k m i) && Nat.eqb (sl (lU k m i)) 3.
Definition dateN (k m i:nat) : nat := if tieN k m i || paidN k m i then lU k m i else S (lU k m i).
Definition wordN (k m i:nat) (d:ldat) (r:Z) : lin3e257_budget.fields := let u:=lU k m i in
 if tieN k m i || paidN k m i then cutFields d r (thirdLength u) (sl u) else if Nat.eqb (sl u) 3 then bareOf d r u (thirdLength u) else dueOf d r u.
Definition frontN (k m i:nat) : lin3f27_link.front->lin3f27_link.front := let u:=lU k m i in
 if tieN k m i then lin3x20_guard.tieFront3 (sl u) else if paidN k m i then (fun _=>lin3x12_guard.cutFront (sl u)) else if Nat.eqb (sl u) 3 then (fun _=>FE) else (fun _=>lin3xt3_lcut.dueFront (sl u)).
Lemma two_names k : dlam (lin3e41_fin.d3K k 80 80 0)=lin3e39_inst.lam3 /\ dkap (lin3e41_fin.d3K k 80 80 0)=lin3e39_inst.kap3K k /\ dP (lin3e41_fin.d3K k 80 80 0)=lin3e514_deficit.upstairs k.
Proof.
 destruct (lin3i43_rows.coord2 k 80 80 0) as (A & B & C). rewrite A,B,C. split;[exact (eq_sym lin3e41_fin.lam3_T)|]. split;[exact (eq_sym (lin3e41_fin.kap3K_T k))|].
 unfold lin3e514_deficit.upstairs. reflexivity.
Qed.
Lemma last_split (g:nat->lin3f27_link.front->lin3f27_link.front) a : forall b i f,lin3xg2_free.lastG g i (a+b) f=lin3xg2_free.lastG g (i+a) b (lin3xg2_free.lastG g i a f).
Proof. induction a as [|a IH];intros b i f;[rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add lin3xg2_free.lastG]. rewrite IH. f_equal. lia. Qed.
Section Kind.

End Kind.
End lin3yb1_ckind.

Module lin3xy2_kind.
(* The kinds of the line's rows when any row may lean.
   rowRest : the missed rows (AP < price < toll) that the laws of lin3xy2_lean do not take: date at least the deadline minus 2, 100 y > 1066 X, or an
   even date below 8.67 X in one of three thin cases. Later files show that these cases do not stop a line level.
   lean_any : any other missed row has a rear and a front. *)
(* What the strip law of lin3xy2_lean leaves out. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap lin3b2_rle
 lin3xy2_tape lin3xy2_rows lin3xy2_step.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation sl := lin3yb1_date.sl.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation carryGap := lin3yb1_ckind.carryGap.
Local Notation paidN := lin3yb1_ckind.paidN.
Local Notation tieN := lin3yb1_ckind.tieN.
Local Notation carryN := lin3yb1_ckind.carryN.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Definition rest_strip (k m i:nat) : Prop := let P:=lSz k i in let y:=lP k i (lU k m i) in
 (y<8*4^Z.of_nat P+11*Z.of_nat P+95)%Z \/
 (~lin3xw4_row.underLimit P y /\ (15*chargeAt P y<=512*4^Z.of_nat P)%Z) \/
 ((512*4^Z.of_nat P<15*chargeAt P y)%Z /\ ~lin3xv9_deep.deepFall P y).
Definition rowRest (k m i:nat) : Prop := lin3yb1_kind.row_miss k m i /\ (lM k m i<=lU k m i+2 \/ (1066*4^Z.of_nat (lSz k i)<100*lP k i (lU k m i))%Z \/
 lU k m i mod 2=0 /\ (100*lP k i (lU k m i)<867*4^Z.of_nat (lSz k i))%Z /\
  (rest_strip k m i \/ (exists j,i=S j /\ carryN k m j=true) /\ (AP (lSz k i)<lX k i (lM k m i) 0)%Z)).
Definition rowGapL (k m i:nat) : Prop := rowRest k m i \/ lin3yb1_kind.row_edge k m i \/ lin3yb1_kind.row_high2 k m i \/ lin3yb1_kind.row_mid2 k m i \/ carryGap k m i.
(* Is row i missed: neither tied nor paid, with a price over AP? *)

Definition missN (k m i:nat) : bool := negb (tieN k m i) && negb (paidN k m i) && Z.ltb (AP (lSz k i)) (lP k i (lU k m i)).
Lemma miss_true k m i : missN k m i=true -> lin3yb1_kind.row_miss k m i.
Proof.
 unfold missN,lin3yb1_ckind.tieN,lin3yb1_ckind.paidN. intro H. apply andb_prop in H as [H A]. apply andb_prop in H as [T B]. apply negb_true_iff in T,B. apply Nat.eqb_neq in T. apply Z.leb_gt in B. apply Z.ltb_lt in A.
 split;[pose proof (lin3yb1_date.date_dead k m i);lia|lia].
Qed.
Lemma miss_false k m i : missN k m i=false -> ~lin3yb1_kind.row_miss k m i.
Proof.
 intros H (L & A & B). unfold missN,lin3yb1_ckind.tieN,lin3yb1_ckind.paidN in H. assert (Ne:lU k m i<>lM k m i) by (clear - L;lia). rewrite (proj2 (Nat.eqb_neq _ _) Ne),(proj2 (Z.leb_gt _ _) B),(proj2 (Z.ltb_lt _ _) A) in H. discriminate.
Qed.
(* The line's decks have the width and the residue of the decks of the other levels. *)
Lemma deck_two k a b c : dh (lin3e41_fin.d3K k a b c)=dh (lin3xu0_row.rD k 0) /\ dc (lin3e41_fin.d3K k a b c)=dc (lin3xu0_row.rD k 0).
Proof. split;cbv [lin3xu0_row.rD lin3e437_six.secondD lin3e41_fin.d3K dh dc];reflexivity. Qed.
Lemma deck_row k j : dh (dscG k j)=dh (lin3xu0_row.rD k (S j)) /\ dc (dscG k j)=dc (lin3xu0_row.rD k (S j)).
Proof.
 destruct j as [|z];[split;cbv [lin3xu0_row.rD lin3i31_tower.dscG lin3h36_four.e4 lin3e41_fin.d4K dh dc];reflexivity|].
 rewrite (lin3xg2_orbit.row_profile k z). split;reflexivity.
Qed.
Definition carryL (k m i:nat) : bool := carryN k m i && negb (missN k m i).
Lemma choose {A:Type} (a0:A) (Pr:nat->A->Prop) N : (forall j,j<=N -> exists a,Pr j a) -> exists f,forall j,j<=N -> Pr j (f j).
Proof.
 induction N as [|N IH];intro H.
 - destruct (H 0 (le_n _)) as (a & Ha). exists (fun _:nat=>a). intros j J. replace j with 0 by lia. exact Ha.
 - destruct IH as (f & Hf0). { intros j J. exact (H j ltac:(lia)). } destruct (H (S N) (le_n _)) as (a & Ha). exists (fun j:nat=>if Nat.eqb j (S N) then a else f j). intros j J.
   destruct (Nat.eqb_spec j (S N)) as [->|Ne];[exact Ha|exact (Hf0 j ltac:(lia))].
Qed.
(* One leaning row of the line, from its rectangle: some rear, some front *)
Section Lean.
Variables (n m i:nat) (d:ldat) (W:Z) (xs:nat->Z) (pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (lU (level n) m i).
Local Notation D := (lM (level n) m i).
Local Notation h := (thirdLength (lU (level n) m i)).
Local Notation q := (sl (lU (level n) m i)).
Hypothesis K : 9<=ka.
Hypothesis I : i+4<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Bw : lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) r=W.
Hypothesis Ma : (16336*W=lin3w11_mass.massR ka i)%Z.
Hypothesis U9 : 9<=u.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D-1) 0<=AP (dP d))%Z.
Hypothesis Upm : u<pm.
Hypothesis Pm : pm<=D<=S pm.
Hypothesis Fh : dh d=dh (lin3xu0_row.rD ka i).
Hypothesis Fc : dc d=dc (lin3xu0_row.rD ka i).
Hypothesis Ms : missN ka m i=true.
Hypothesis NG : ~rowGapL ka m i.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma val w a : a<=w -> valueAt d r w a=lX ka i w a. Proof. exact (lin3yb1_rect.value_is ka i d r w a W (proj1 R) El Ek Bw Ma). Qed.
Theorem lean_any : exists o fo,forall v,endM d r h u pm v (Some o) /\ keepM d r u pm (Some o) /\ linkM false d r u D D v (Some o) (fun _=>fo) /\
 (((valueAt d r D 0<=AP (dP d))%Z \/ spentMark d r D) -> (u mod 2=0 -> (100*lP ka i u<867*4^Z.of_nat (lSz ka i))%Z -> (lX ka i D 0<=AP (lSz ka i))%Z) -> linkM true d r u D (S D) v (Some o) (fun _=>fo)).
Proof.
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). destruct (miss_true _ _ _ Ms) as (Lt & Ab & Bt).
 assert (Pr:rowPrice d r u=lP ka i u) by (change (valueAt d r u (u/2)=lP ka i u);apply val;apply Nat.Div0.div_le_upper_bound;lia).
 assert (Sz:dP d=lSz ka i) by exact Ep.
 assert (NR:~rowRest ka m i) by (intro G;apply NG;left;exact G).
 assert (Eg:u+2<D). { destruct (le_lt_dec D (u+2)) as [E|E];[exfalso;apply NR;exact (conj (conj Lt (conj Ab Bt)) (or_introl E))|exact E]. }
 assert (Tp:(100*lP ka i u<=1066*4^Z.of_nat (lSz ka i))%Z).
 { destruct (Z_le_gt_dec (100*lP ka i u) (1066*4^Z.of_nat (lSz ka i))) as [E|E];[exact E|exfalso;apply NR]. split;[exact (conj Lt (conj Ab Bt))|right;left;lia]. }
 assert (Eu':thirdDate h+q=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK ka (S i) v) Big Eu') as BigT.
 assert (Upm':S u<pm) by lia. assert (Ab':(AP (dP d)<rowPrice d r u)%Z) by (rewrite Pr,Sz;exact Ab). assert (Tp':(100*rowPrice d r u<=1066*4^Z.of_nat (dP d))%Z) by (rewrite Pr,Sz;exact Tp).
 pose proof (lin3xy2_lean.lean_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KL.
 pose proof (lin3xy2_lean.strip_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KS.
 pose proof (lin3xy2_lean.train_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KT.
 rewrite Eu' in KL,KS,KT. specialize (KL Upm' Pm Ab' Tp'). specialize (KS Upm' Pm Ab' Tp' Fh Fc). specialize (KT Upm' Pm Ab' Tp' Fh Fc).
 assert (Dc:(u mod 2=0 /\ (100*lP ka i u<867*4^Z.of_nat (lSz ka i))%Z) \/ (u mod 2=0 -> (867*4^Z.of_nat (dP d)<=100*rowPrice d r u)%Z)).
 { destruct (Nat.eq_dec (u mod 2) 0) as [E|E];[|right;intro;contradiction]. rewrite Pr,Sz. destruct (Z_lt_ge_dec (100*lP ka i u) (867*4^Z.of_nat (lSz ka i))) as [L|L];[left;exact (conj E L)|right;intros _;lia]. }
 destruct Dc as [(Ev & Lo)|Hi].
 - assert (NS:~rest_strip ka m i). { intro G. apply NR. split;[exact (conj Lt (conj Ab Bt))|do 2 right;split;[exact Ev|split;[exact Lo|left;exact G]]]. }
   unfold rest_strip in NS. cbv zeta in NS.
   assert (Sl:(8*4^Z.of_nat (dP d)+11*Z.of_nat (dP d)+95<=rowPrice d r u)%Z).
   { rewrite Pr,Sz. destruct (Z_lt_ge_dec (lP ka i u) (8*4^Z.of_nat (lSz ka i)+11*Z.of_nat (lSz ka i)+95)) as [L|L];[exfalso;apply NS;left;exact L|lia]. }
   assert (Dl:lin3xw4_row.underLimit (dP d) (rowPrice d r u) \/ lin3xy2_lean.trainAt (dP d) (rowPrice d r u)).
   { rewrite Pr,Sz. assert (Dl:{lin3xw4_row.underLimit (lSz ka i) (lP ka i u)}+{~lin3xw4_row.underLimit (lSz ka i) (lP ka i u)}) by apply Z_le_dec.
     destruct Dl as [L|L];[left;exact L|right]. destruct (Z_le_gt_dec (15*chargeAt (lSz ka i) (lP ka i u)) (512*4^Z.of_nat (lSz ka i))) as [A|A];[exfalso;apply NS;right;left;exact (conj L A)|].
     assert (Dd:lin3xv9_deep.deepFall (lSz ka i) (lP ka i u) \/ ~lin3xv9_deep.deepFall (lSz ka i) (lP ka i u)).
     { unfold lin3xv9_deep.deepFall. destruct (lin3xu2_core.cascadeH (lSz ka i) (lSz ka i/2-1) (lP ka i u)) as [ws [[[q0 e] T] v0]]. destruct (Z_le_dec (T+8*Z.of_N (lin3b1_jump.LpN q0)+6+lin3e774_residue.scale (lSz ka i/2)) 0) as [Y|Y];[left|right];exact Y. }
     destruct Dd as [Y|Y];[split;[change (lin3e774_residue.scale (lSz ka i)) with (4^Z.of_nat (lSz ka i))%Z;(clear - A;lia)|exact (conj Lo Y)]|exfalso;apply NS;do 2 right;split;[(clear - A;lia)|exact Y]]. }
   assert (Two:exists o fo,lin3xy2_lean.leanGives d xs h q D pm o fo (valueAt d r D 0<=AP (dP d))%Z).
   { destruct Dl as [L|L].
     - destruct (KS Ev Sl L) as (e & G). do 2 eexists. unfold lin3xy2_lean.leanGives in *. rewrite Eu' in G |- *. exact G.
     - pose proof (KT Ev L) as G. do 2 eexists. unfold lin3xy2_lean.leanGives in *. rewrite Eu' in G |- *. exact G. }
   destruct Two as (o & fo & G). exists o,fo. intro v. unfold lin3xy2_lean.leanGives in G. rewrite Eu' in G. destruct (G v) as (A & B & C & E).
   split;[exact A|]. split;[exact B|]. split;[exact C|]. intros _ Cp. apply E. rewrite val by (clear;lia). rewrite Sz. exact (Cp Ev Lo).
 - specialize (KL Hi). do 2 eexists. intro v. unfold lin3xy2_lean.leanGives in KL. rewrite Eu' in KL. destruct (KL v) as (A & B & C & E). split;[exact A|]. split;[exact B|]. split;[exact C|]. intros Sv _. exact (E Sv).
Qed.
End Lean.
Section Kind.

End Kind.
End lin3xy2_kind.

Module lin3yb1_kindA.
(* The rows of the line with the row kinds as an argument.
   rowFacts n m i d W xs pm : all that is known of row i+2 (sizes, rectangle, mass, deadline). rowLaw n m b cy i : the interface. From rowFacts: some
   date t, word v, rear o, front f with the row's end, keep and walk; b = the row below carries (this row is visited once more), cy = this row carries.
   To cover a new kind of row, prove rowLaw for it. *)
(* The facts of one row *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap lin3b2_rle
 lin3xy2_tape lin3xy2_rows lin3xy2_step.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation sl := lin3yb1_date.sl.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation two_names := lin3yb1_ckind.two_names.
Local Notation FV := lin3f27_link.FV.
Local Notation front := lin3f27_link.front.
Local Notation rear := (option (list run->list run)).
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Definition rowFacts (n m i:nat) (d:ldat) (W:Z) (xs:nat->Z) (pm:nat) : Prop :=
 let ka:=level n in let r:=xs 0 in let u:=lU ka m i in let D:=lM ka m i in let h:=thirdLength u in let q:=sl u in
 (9<=ka /\ i+4<=ka) /\ (dlam d=lamT (S i) /\ dkap d=kapT ka (S i) /\ dP d=PL ka (S (S i))) /\
 lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2) /\ (lin3e318_three.rapid d /\ lin3e695_drop.linedUp d /\ lin3e579_class.compatible d) /\
 (dh d<=4*ka+20 /\ (4*dM d<=4^Z.of_nat (dP d))%Z) /\ (lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) r=W /\ (16336*W=lin3w11_mass.massR ka i)%Z) /\
 (9<=u /\ lin3yb7_ready.dateOK ka (S i) u) /\ (valueAt d r (D-1) 0<=AP (dP d))%Z /\ (u<pm /\ pm<=D<=S pm) /\
 (i<=1 -> lin3e774_residue.middle (dP d) (rowPrice d r u) -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) (rowPrice d r u))) /\
 (i<=1 -> forall h b c x,lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
   (0<=lin3e229_hit.hitY (dP d) b c x)%Z -> (8*lin3e229_hit.hitY (dP d) b c x+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c x)) /\
 (dh d=dh (lin3xu0_row.rD ka i) /\ dc d=dc (lin3xu0_row.rD ka i)) /\ (1<=i -> pm=D).
(* The window that a row needs. *)
Definition roomR (d:ldat) (r:Z) (t mm:nat) : Prop := Pnx (dP d)+39+rowGrow d r t mm+4<=lin3e714_train.limit (dP d).
Definition markR (d:ldat) (r:Z) (D:nat) : Prop := (valueAt d r D 0<=AP (dP d))%Z \/ spentMark d r D.
(* The interface *)
Definition rowGives (b cy:bool) (d:ldat) (r:Z) (u D h pm t:nat) (v:lin3e257_budget.fields) (o:rear) (f:front->front) : Prop :=
 endBM cy d r h t pm v o /\ keepM d r t pm o /\ (roomR d r t D -> linkM false d r t D D v o f) /\
 (b=true -> markR d r D -> roomR d r t (S D) -> linkM true d r t D (S D) v o f) /\ u<=t<D /\ (cy=true -> forall fr,f fr<>FV).
Definition rowLaw (n m:nat) (b cy:bool) (i:nat) : Prop := forall d W xs pm,rowFacts n m i d W xs pm ->
 exists t v o f,rowGives b cy d (xs 0) (lU (level n) m i) (lM (level n) m i) (thirdLength (lU (level n) m i)) pm t v o f.
Lemma choose {A:Type} (a0:A) (Pr:nat->A->Prop) N : (forall j,j<=N -> exists a,Pr j a) -> exists f,forall j,j<=N -> Pr j (f j).
Proof. exact (@lin3xy2_kind.choose A a0 Pr N). Qed.
Section Kind.
Variables (n m c:nat).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation h2x := (lin3yb1_date.h2 (level n) m).
Local Notation q2 := (lin3yb1_date.s2 (level n) m).
Local Notation Hf := (lin3yb1_date.hf (level n) m).
Local Notation qf := (lin3yb1_date.sf (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Hypothesis K : 9<=ka.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : U 0<m.
Hypothesis CM : c<M.
(* The row kinds *)

Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Two := lin3xy1_kind.Two n m c K Lim Tp NT CM.
Let Rect := lin3xy1_kind.Rect n m c K Lf Lim Tp NT CM.
Let two_dt := lin3yb1_kind.two_dt n m K Tp.
Let row_dt := lin3yb1_kind.row_dt n m K Tp.
Let row_mj := lin3yb1_kind.row_mj n m.
Let low := lin3yb1_kind.low n m K Tp.
Let base2 := lin3yb1_kind.base2 n m K Lim.
Let Ch := lin3yb1_kind.Ch n m c K Tp NT CM.
Let EMk := lin3yb1_kind.EM n K.
Let Dok i : i+5<=ka -> lin3yb7_ready.dateOK ka (S i) (U i).
Proof. intro I. apply lin3yb7_ready.date_top;[exact K7|exact I|]. pose proof Tp as (_ & _ & _ & _ & T & _). rewrite T. apply le_n. Qed.
Let Sl : lin3yb7_ready.rowSlots q2 qf.
Proof. split;[|intro j];(unfold lin3yb1_date.s2,lin3yb1_date.sf,sl;match goal with |- ?a mod 4<=3 => pose proof (Nat.mod_upper_bound a 4 ltac:(discriminate)) end;lia). Qed.
Let Lm : ka<=16*m+43.
Proof. pose proof (proj1 (lin3yb1_date.hf_two ka m K Tp)) as A. pose proof (proj1 Ch) as B. unfold dt2,thirdDate in B. clear - A B. lia. Qed.
(* The facts hold for every row that is not tied *)
Lemma facts_row j : j<=M -> U (S j)<D (S j) -> rowFacts n m (S j) (ds j) (lin3ex6u_y01h_rows.rowW ka j) (xs j) (D (S j)).
Proof.
 intros J Lt. pose proof (row_dt j J) as Edt. pose proof (row_mj j) as Emj. pose proof (low (S j) ltac:(lia)) as L49. pose proof EMk as EM.
 destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). destruct (lin3xg2_orbit.facts_row n M K EM j J) as (_ & Ra & Li & Co & Dh). pose proof (Rect j J) as R.
 pose proof (Dok (S j) ltac:(lia)) as Big.
 pose proof (lin3xy1_kind.zero_row n m c K Lf Lim Tp NT CM j J) as Ze. rewrite Emj in Ze.
 unfold rowFacts. cbv zeta. split;[split;[exact K|lia]|]. split;[exact (conj El (conj Ek Ep))|]. split;[exact R|]. split;[exact (conj Ra (conj Li Co))|].
 split;[exact (conj Dh (lin3xt3_lorbit.row_money n j))|]. split;[exact (conj (lin3xy1_kind.base_row n m c K Lf Lim Tp NT CM j J) (lin3xg2_rows.row_mass n K j))|].
 split;[split;[lia|exact Big]|]. split;[exact Ze|]. split;[lia|]. split;[|split;[|split;[exact (lin3xy2_kind.deck_row ka j)|intros _;reflexivity]]].
 - intros J0 Mi. assert (j=0) by (clear - J0;lia). subst j. rewrite <-Edt in Mi|-*. set (x:=dt Hf qf 0) in *. revert Mi.
   apply (lin3e774_third.third_good ka (rowPrice (ds 0) (xs 0 0) x) ltac:(clear - K;lia)).
   pose proof (lin3i37_row.marked_age (ds 0) (xs 0 0) x 2 (proj1 R) Co El (lin3yb7_ready.date_age ka (ds 0) 2 x Dh ltac:(rewrite Edt;exact Big))) as Mk.
   specialize (Mk x (x/2) (le_n _) (le_n _)). assert (E1:dh (ds 0)=ka+9) by reflexivity. rewrite E1 in Mk. assert (E2:forall a:Z,a=dc (ds 0) -> a=dc (lin3h36_four.e4 ka 0)) by (intros a Ha;exact Ha). apply E2 in Mk. clear - Mk.
   assert (E3:forall d r v,rowPrice d r v=valueAt d r v (v/2)) by reflexivity. rewrite E3. revert Mk. generalize (valueAt (ds 0) (xs 0 0) x (x/2)). intros y Mk. rewrite Mk. unfold lin3h36_four.e4,lin3e41_fin.d4K,lin3e41_tow.dc. reflexivity.
 - intros J0 h b c0 x. assert (j=0) by lia. subst j. unfold lin3ex6u_y01h_rows.rowW. rewrite <-lin3i40_rows.unit_three. exact (lin3yb1_one.ready_three ka h (ds 0) b c0 x K7 El Ek Ep).
Qed.
Lemma facts_two : rowFacts n m 0 d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) m.
Proof.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). pose proof two_dt as Edt. pose proof (low 0 ltac:(lia)) as L49.
 assert (Ed:D 0=S m) by reflexivity. pose proof (Dok 0 ltac:(lia)) as Big.
 assert (Ze:(valueAt d2 amK (D 0-1) 0<=AP (dP d2))%Z) by (rewrite Ed;replace (S m-1) with m by (clear - K7 L49 NT;lia);exact (lin3xy1_kind.zero_two n m c K Lim Tp NT CM)).
 assert (Bw:lin3e27_geo.vL (lamT 1) (kapT ka 1) amK=lin3h32_rows.W2 ka).
 { pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Two))))) 0 ltac:(lia)) as M0. unfold lin3h32_line.massG in M0. rewrite El,Ek in M0. rewrite Z.pow_0_r in M0. rewrite Z.mul_1_l in M0. exact M0. }
 assert (Ma:(16336*lin3h32_rows.W2 ka=lin3w11_mass.massR ka 0)%Z) by (rewrite <-Bw,base2;exact (lin3x12_line.line_two ka K7)).
 unfold rowFacts. cbv zeta. split;[split;[exact K|(clear - K7;lia)]|]. split;[exact (conj El (conj Ek Ep))|]. split;[exact Two|].
 split;[exact (conj (lin3xg2_orbit.two_rapid n K) (conj (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K)))|].
 split;[exact (conj (lin3xg2_orbit.two_size n K) (lin3xt3_lorbit.two_money n))|]. split;[exact (conj Bw Ma)|]. split;[split;[lia|exact Big]|]. split;[exact Ze|]. split;[(clear - Ed K7 NT;lia)|].
 split;[|split;[|split;[exact (lin3xy2_kind.deck_two ka 80 80 0)|intro I1;exfalso;clear - I1;lia]]].
 - intros _. apply (lin3e786_good.second_good ka (rowPrice d2 amK (U 0)) ltac:(clear - K;lia)). rewrite <-Edt.
   exact (lin3i37_row.marked_age d2 amK (dt2 h2x q2) 1 (proj1 Two) (lin3xg2_orbit.compatible_two n K) eq_refl (lin3yb7_ready.date_age ka d2 1 (dt2 h2x q2) (lin3xg2_orbit.two_size n K) ltac:(rewrite Edt;exact Big)) _ _ (le_n _) (le_n _)).
 - intros _ h b c0 x. destruct (two_names ka) as (Pa & Pb & Pc). pose proof (lin3yb1_one.ready_two ka h d2 b c0 x K7 Pa Pb Pc) as Rt. cbv zeta in Rt. exact Rt.
Qed.

End Kind.
End lin3yb1_kindA.

Module lin3yb1_ckind6.
(* The kind of one untied row of the line, carries included (any_kind). rowGapC k m i : the named cases that it leaves: missed, near its deadline, spent
   at a high or middle price, and a carrying row in carry_top, carry_mid or carry_tied. Later files give each of them a law. *)
(* The named cases of a carrying row. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation sl := lin3yb1_date.sl.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation linkC := lin3yb1_crows.linkC.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Notation rowEnd := lin3ya3_rows.rowEnd.
Local Notation carryEnd := lin3yb1_carry.carryEnd.
Local Notation carry_top := lin3yb1_ckind.carry_top.
Local Notation carry_mid := lin3yb1_ckind.carry_mid.
Local Notation carry_tied := lin3yb1_ckind.carry_tied.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Definition carryGap (k m i:nat) : Prop := carry_top k m i \/ carry_mid k m i \/ carry_tied k m i.
Definition rowGapC (k m i:nat) : Prop := lin3yb1_kind.row_miss k m i \/ lin3yb1_kind.row_edge k m i \/ lin3yb1_kind.row_high2 k m i \/ lin3yb1_kind.row_mid2 k m i \/ carryGap k m i.
Local Notation paidN := lin3yb1_ckind.paidN.
Local Notation tieN := lin3yb1_ckind.tieN.
Local Notation carryN := lin3yb1_ckind.carryN.
Local Notation dateN := lin3yb1_ckind.dateN.
Local Notation wordN := lin3yb1_ckind.wordN.
Local Notation frontN := lin3yb1_ckind.frontN.
Section Any.
Variables (n m i:nat) (d:ldat) (W:Z) (xs:nat->Z) (pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (lU (level n) m i).
Local Notation D := (lM (level n) m i).
Local Notation h := (thirdLength (lU (level n) m i)).
Local Notation q := (sl (lU (level n) m i)).
Hypothesis K : 9<=ka.
Hypothesis I : S i<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Bw : lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) r=W.
Hypothesis Ma : (16336*W=lin3w11_mass.massR ka i)%Z.
Hypothesis U9 : 9<=u.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D-1) 0<=AP (dP d))%Z.
Hypothesis Upm : u<pm.
Hypothesis Pm : pm<=D<=S pm.
Hypothesis NG : ~rowGapC ka m i.
Hypothesis Gd : i<=1 -> lin3e774_residue.middle (dP d) (rowPrice d r u) -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) (rowPrice d r u)).
Hypothesis Rd : i<=1 -> forall h b c x,lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
   (0<=lin3e229_hit.hitY (dP d) b c x)%Z -> (8*lin3e229_hit.hitY (dP d) b c x+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c x).
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma val w a : a<=w -> valueAt d r w a=lX ka i w a. Proof. exact (lin3yb1_rect.value_is ka i d r w a W (proj1 R) El Ek Bw Ma). Qed.
Lemma Mp : (0<W)%Z. Proof. pose proof (lin3w11_mass.massR_pos ka i ltac:(clear - K;lia)). lia. Qed.
Lemma price_n : rowPrice d r u=lP ka i u. Proof. change (valueAt d r u (u/2)=lP ka i u). apply val. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Theorem any_kind : tieN ka m i=false ->
 (if carryN ka m i then carryEnd d r h (dateN ka m i) pm (wordN ka m i d r) else rowEnd d r h (dateN ka m i) pm (wordN ka m i d r)) /\ keepRow d r (dateN ka m i) pm /\
 linkC false d r (dateN ka m i) D D (wordN ka m i d r) (frontN ka m i) /\
 (((valueAt d r D 0<=AP (dP d))%Z \/ spentMark d r D) -> linkC true d r (dateN ka m i) D (S D) (wordN ka m i d r) (frontN ka m i)) /\
 u<=dateN ka m i<D /\ (carryN ka m i=true -> forall fr,frontN ka m i fr<>lin3f27_link.FV).
Proof.
 intro Nt. destruct (lin3yb1_date.split_date u U9) as (Eu & Q). pose proof price_n as Pr. pose proof Mp as Mp0.
 assert (Ltd:u<D) by (unfold lin3yb1_ckind.tieN in Nt;apply Nat.eqb_neq in Nt;pose proof (lin3yb1_date.date_dead ka m i);lia).
 assert (V8:(4^Z.of_nat (dP d)<=8*rowPrice d r u)%Z).
 { rewrite Pr,Ep. destruct (proj1 (proj2 (lin3yb1_date.date_line ka m i))) as [E|E];[lia|]. exact (lin3yb1_kind.eighth _ (lin3yb1_date.lCeil ka i) _ (lin3w11_rows.size_ge ka i (PeanoNat.Nat.lt_le_incl _ _ K7)) eq_refl E). }
 assert (Eu':thirdDate h+q=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK ka (S i) v) Big Eu') as BigT.
 pose proof (lin3yb1_spare.paid_kind6 n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Q BigT Zero ltac:(rewrite Eu';exact Upm) Pm) as Kp.
 pose proof (lin3xy1_cone.due_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Bw Mp0 BigT Zero) as Kd.
 pose proof (lin3xy1_cone.carry_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Bw Mp0 Q BigT Zero) as Kc.
 rewrite Eu' in Kp,Kd,Kc. unfold lin3yb1_ckind.carryN,lin3yb1_ckind.dateN,lin3yb1_ckind.wordN,frontN. cbv zeta. rewrite Nt. cbn [orb negb andb].
 assert (Sz:PL ka (S (S i))=lSz ka i) by reflexivity.
 destruct (paidN ka m i) eqn:Pb;cbn [orb negb andb].
 - unfold lin3yb1_ckind.paidN in Pb. apply Z.leb_le in Pb. destruct (Kp ltac:(rewrite Pr,Ep;exact Pb)) as (A & B & C & E).
   split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[|split;[(clear - Ltd;lia)|discriminate]].
   intros Sv. exact (E Sv).
 - unfold lin3yb1_ckind.paidN in Pb. apply Z.leb_gt in Pb.
   assert (Cap:(lP ka i u<=AP (lSz ka i))%Z).
   { destruct (Z_lt_ge_dec (AP (lSz ka i)) (lP ka i u)) as [A|A];[exfalso;apply NG;left;split;[exact Ltd|(clear - A Pb;lia)]|(clear - A;lia)]. }
   assert (Eg:u+2<D).
   { destruct (le_lt_dec D (u+2)) as [E|E];[exfalso;apply NG;right;left;split;[exact Ltd|split;[exact Cap|exact E]]|exact E]. }
   destruct (Nat.eqb_spec q 3) as [Q3|Q3].
   + (* carry *)
     assert (Rc:row_carry ka m i) by exact (conj Ltd (conj Cap Q3)).
     assert (Nc:~carryGap ka m i) by (intro G;apply NG;do 4 right;exact G).
     assert (C11:(2*lP ka i u<=11*4^Z.of_nat (lSz ka i))%Z).
     { destruct (Z_le_dec (2*lP ka i u) (11*4^Z.of_nat (lSz ka i))) as [H|H];[exact H|exfalso;apply Nc;left;split;[exact Rc|left;exact (proj1 (Z.nle_gt _ _) H)]]. }
     specialize (Kc ltac:(clear - Eg Pm;lia) Pm V8 ltac:(clear - Eg;lia) ltac:(rewrite Pr,Ep;exact Pb) Q3 ltac:(rewrite Pr,Ep;exact Cap) ltac:(rewrite Pr,Ep;exact C11)).
     destruct Kc as (A & B & C & E).
     * intro Mi. destruct (le_lt_dec i 1) as [I1|I1];[exact (Gd I1 Mi)|exfalso]. apply Nc. right;left. split;[exact Rc|]. split;[(clear - I1;lia)|]. destruct Mi as (M1 & M2). unfold lin3e774_residue.scale in M1,M2. rewrite Pr,Ep in M1,M2. exact (conj M1 M2).
     * destruct (le_lt_dec i 1) as [I1|I1];[right;intros b c;exact (Rd I1 h b c _)|left].
       rewrite Pr,Ep. destruct (Z_lt_ge_dec (lP ka i u) (5*4^Z.of_nat (lSz ka i))) as [H|H];[exact H|exfalso]. apply Nc. left. split;[exact Rc|right;split;[(clear - I1;lia)|(clear - H;lia)]].
     * split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact E|]. split;[(clear - Eg;lia)|]. intros _ fr. discriminate.
   + (* due *)
     assert (Du:lin3xt3_lrows.dueKind i d r u q).
     { unfold lin3xt3_lrows.dueKind. rewrite Pr,Ep. change (PL ka (S (S i))) with (lSz ka i).
       destruct (Nat.eq_dec q 1) as [Q1|Q1];[left|right;split;[(clear - Q Q1 Q3;lia)|exact Cap]].
       split;[exact Q1|]. split;[|split;[exact Cap|split;[exact Pb|]]].
       - destruct (Z_lt_ge_dec (352*4^Z.of_nat (lSz ka i)) (15*chargeAt (lSz ka i) (lP ka i u))) as [H|H];[exfalso|(clear - H;lia)]. apply NG. do 2 right;left. exact (conj Ltd (conj Cap (conj Q1 H))).
       - destruct (le_lt_dec i 1) as [I1|I1];[left;exact I1|right]. destruct (Z_lt_ge_dec (112*4^Z.of_nat (lSz ka i)) (15*chargeAt (lSz ka i) (lP ka i u))) as [H|H];[exfalso|(clear - H;lia)]. apply NG. do 3 right;left. exact (conj Ltd (conj Cap (conj Q1 (conj I1 H)))). }
     destruct (Kd ltac:(clear - Eg Pm;lia) Pm V8 ltac:(clear - Eg;lia) i Du) as (A & B & C & E).
     { intros Q1 Mi. destruct Du as [(_ & _ & _ & _ & [X|X])|([X|X] & _)];[exact (Gd X Mi)|exfalso;exact (lin3xt3_lorbit.no_middle _ _ X Mi)|(clear - Q1 Q3 X;lia)|(clear - Q1 Q3 X;lia)]. }
     split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact E|]. split;[(clear - Eg;lia)|discriminate].
Qed.
End Any.
Section Kind.

End Kind.
End lin3yb1_ckind6.

Module lin3yb1_kind9.
(* Row laws of the line in the form of lin3yb1_kindA.rowLaw.
   rowGap9 k m i : rowRest (missed, outside the leaning laws), row_edge, row_high2, row_mid2, or carry_top, carry_mid, carry_tied. goneAt : a missed row
   on an even low date whose marker 0 is spent at the deadline. law9 : a row off rowGap9 has a law; visited once more too, off goneAt. Later files give
   laws to the rows of rowGap9 too (lin3yb7_step.law_all). *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap lin3b2_rle
 lin3xy2_tape lin3xy2_rows lin3xy2_step lin3yb1_kindA.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Local Notation tieN := lin3yb1_ckind.tieN.
Local Notation carryN := lin3yb1_ckind.carryN.
Local Notation dateN := lin3yb1_ckind.dateN.
Local Notation wordN := lin3yb1_ckind.wordN.
Local Notation frontN := lin3yb1_ckind.frontN.
Local Notation front := lin3f27_link.front.
Local Notation rowRest := lin3xy2_kind.rowRest.
Local Notation missN := lin3xy2_kind.missN.
Local Notation carryL := lin3xy2_kind.carryL.
Local Notation carryG6 := lin3yb1_ckind6.carryGap.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Definition rowGap9 (k m i:nat) : Prop := rowRest k m i \/ lin3yb1_kind.row_edge k m i \/ lin3yb1_kind.row_high2 k m i \/ lin3yb1_kind.row_mid2 k m i \/ carryG6 k m i.
Definition goneAt (k m i:nat) : Prop := lin3yb1_kind.row_miss k m i /\ lU k m i mod 2=0 /\ (100*lP k i (lU k m i)<867*4^Z.of_nat (lSz k i))%Z /\ (AP (lSz k i)<lX k i (lM k m i) 0)%Z.

(* The law of a row off the gaps *)
Theorem law9 n m b i : ~rowGap9 (level n) m i -> (b=true -> ~goneAt (level n) m i) -> lU (level n) m i<lM (level n) m i -> rowLaw n m b (carryL (level n) m i) i.
Proof.
 intros NG Gn Lt d W xs pm F. set (ka:=level n) in *. unfold rowFacts in F. cbv zeta in F. fold ka in F.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Ze & (Up & Pm) & Gd & Rd & (Fh & Fc) & _).
 assert (Tb:tieN ka m i=false) by (unfold lin3yb1_ckind.tieN;apply Nat.eqb_neq;lia). unfold rowGives.
 destruct (missN ka m i) eqn:Ms.
 - assert (Cs:carryL ka m i=false) by (unfold lin3xy2_kind.carryL;rewrite Ms;apply andb_false_r). rewrite Cs.
   assert (NL:~lin3xy2_kind.rowGapL ka m i).
   { pose proof (lin3xy2_kind.miss_true _ _ _ Ms) as (_ & Ab & _). intros [G|[G|[G|[G|G]]]].
     - apply NG;left;exact G.
     - destruct G as (_ & Cap & _). lia.
     - apply NG;do 2 right;left;exact G.
     - apply NG;do 3 right;left;exact G.
     - assert (Rc:row_carry ka m i) by (destruct G as [G|[G|[G|G]]];exact (proj1 G)). destruct Rc as (_ & Cap & _). lia. }
   destruct (lin3xy2_kind.lean_any n m i d W xs pm K I El Ek Ep R Ra Li Co Dh Mny Bw Ma U9 Big Ze Up Pm Fh Fc Ms NL) as (o & fo & Any).
   destruct (Any (wordN ka m i d (xs 0))) as (A & B & C & E). exists (lU ka m i),(wordN ka m i d (xs 0)),(Some o),(fun _:front=>fo).
   split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[|split;[lia|discriminate]].
   intros Eb Mk _. apply (E Mk). intros Ev Lo. destruct (Z_lt_ge_dec (AP (lSz ka i)) (lX ka i (lM ka m i) 0)) as [H|H];[exfalso|exact (Z.ge_le _ _ H)].
   exact (Gn Eb (conj (lin3xy2_kind.miss_true _ _ _ Ms) (conj Ev (conj Lo H)))).
 - assert (Cq:carryL ka m i=carryN ka m i) by (unfold lin3xy2_kind.carryL;rewrite Ms;apply andb_true_r). rewrite Cq.
   assert (N6:~lin3yb1_ckind6.rowGapC ka m i).
   { intros [G|G];[exact (lin3xy2_kind.miss_false _ _ _ Ms G)|apply NG;right;exact G]. }
   destruct (lin3yb1_ckind6.any_kind n m i d W xs pm K ltac:(fold ka;lia) El Ek Ep R Ra Li Co Dh Mny Bw Ma U9 Big Ze Up Pm N6 Gd Rd Tb) as (A & B & C & E & T & F). fold ka in A,B,C,E,T,F.
   exists (dateN ka m i),(wordN ka m i d (xs 0)),(@None (list run->list run)),(frontN ka m i).
   split;[unfold endBM;destruct (carryN ka m i);[exact (conj A eq_refl)|exact (end_plain _ _ _ _ _ _ A)]|]. split;[exact B|].
   split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. exact (conj T F).
Qed.
Section Kind.

End Kind.
End lin3yb1_kind9.

Module lin3xz0_slot.
(* From a slot to a row kind on the line.
   slot_kind : one row given by its rectangle, even or odd date u = thirdDate h + q, price between 4^P and AP, any tape writer `back` that the turn leaves behind (lin3xx7_strip.deepWalk), whose slot a register reads
               (lin3xx7_law.slotRead, front f): row end, one visit more, the walk at the deadline, and one date past it with marker 0 saved or spent.   A row like this does not carry.
   So a new tape shape needs a deepWalk and a slotRead only. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape
 lin3xy2_rows.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation rD := lin3xu0_row.rD.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Hypothesis K : 9<=ka.
Hypothesis I : i+4<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Q : q<=3.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Cap : (y<=AP P)%Z.
Hypothesis Hi : (4^Z.of_nat P<=y)%Z.
Let U13 : 13<=u := lin3xy2_lean.u13 n i h q Big.
Let Viab := lin3xy2_lean.Vi d W xs h q R.
Let Rg := lin3xy2_lean.RA d W xs h q R.
Let Plain := lin3xy2_lean.Pl n i d W xs h q K El Ek Ep R.
Let Marked := lin3xy2_lean.Mk n i d W xs h q El R Co Dh Big.
Let Dur := lin3xy2_lean.Du n i d W xs h q El R Li Co Dh Big.
Let Szs := lin3xy2_lean.sizes d W xs h q R.
Let Clr := lin3xy2_lean.Cl n i d W xs h q K I El Ek Ep R Ra Big.
Lemma money : (dM d<y)%Z.
Proof. destruct Szs as (_ & B & _). pose proof Mny as C. pose proof Hi as D. clear - B C D. lia. Qed.
Lemma keep_u o : keepM d r u pm (Some o).
Proof. split;[exact Upm|]. split;[exact Viab|]. split;[exact Ra|]. split;[exact Li|]. exact (lin3e766_growth.restart_visits d r (S i) u Viab El Ra Dur Marked money). Qed.
Lemma price_top : (0<y /\ 100*y<=1066*4^Z.of_nat P)%Z.
Proof. destruct Szs as (Ap & Sp & Bg). pose proof Hi as Lo. pose proof Cap as C. clear - Lo C Ap Sp. lia. Qed.
Lemma guards_at m : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xz0_layer.layerDate d r u m (S i).
Proof.
 intros Hm Z0. split;[exact Rg|]. split;[exact Plain|]. split;[exact (lin3xy2_lean.Kp0 n i d K Ek)|]. split;[exact (lin3xy2_lean.rdy n i d W xs h q El R Ra Li Co Dh Big m)|]. split;[exact Hm|]. split;[clear - U13;lia|].
 split;[exact money|]. split;[exact (proj1 price_top)|]. split;[exact (proj2 price_top)|exact (lin3xy2_lean.mark_pos d xs m ltac:(clear - Hm U13;lia) Z0)].
Qed.
Let Lt : S u<D0. Proof. pose proof Pm as A. pose proof Upm as B. clear - A B. lia. Qed.
(* From the slot to the row: the tape left by the word above, written back by the returning register, and read by the next one *)
Variables (back:nat->Z->N->list run->list run) (f:lin3f27_link.front).
Hypothesis Walk : lin3xx7_strip.deepWalk d r u back.
Hypothesis Slot : exists j g b,returnFields d r u=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g.
Definition slotRear : list run->list run := fun T=>lin3xw4_visit.deepSlot back d y (returnFields d r u) T.
Hypothesis Read : forall mg,lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3xx7_law.slotRead P mg f slotRear.
Lemma slot_turns : turnsTo d r u slotRear.
Proof.
 intros T z j G a b _ EF. unfold slotRear. pose proof (proj2 (proj2 Szs)) as Bg. pose proof (lin3xy2_lean.scales n i d K I Ep Fh) as (H2 & H3).
 pose proof (lin3xz0_layer.old_intact d r u D0 (S i) (guards_at D0 Lt Zero)) as Old.
 destruct Slot as (js & g & b' & F & Fee). rewrite EF in F. injection F as -> -> -> ->. rewrite EF.
 exact (lin3xx7_strip.deep_turn d r u Viab Ra ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Cap back js g b' T Walk Fee).
Qed.
Lemma row_okay : lin3h97_row.rowOK d r (S u).
Proof.
 destruct (lin3f56_lean.lean_triple d r (S u) Plain Ra ltac:(clear - U13;lia) Clr) as (Hp & Hm & He). split;[pose proof (proj2 (proj2 Szs)) as B;clear - U13 B;lia|exact (conj Li (conj Hp (conj Hm He)))].
Qed.
Lemma slot_saved m mg fr lo hi : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u m+4<=lin3e714_train.limit P ->
 lin3xv4_link.walkB mg P (fr,3) (f,3) lo hi (rowGrow d r u m) 1 (fun T=>lin3e766_roll.afterPasses d r (S u) (u/2) m (slotRear T)).
Proof.
 intros Hm Z0 R0 R1 L1 L2. pose proof (guards_at m Hm Z0) as H.
 exact (lin3xy4_walk.saved_gen d r u m (proj2 (proj2 Szs)) Plain row_okay Hm (lin3xy2_lean.mark_pos d xs m ltac:(clear - Hm U13;lia) Z0) (lin3xz0_layer.layers d r u m (S i) H) slotRear f mg fr lo hi (Read mg R0 R1) R0 R1 L1 L2).
Qed.
Theorem slot_kind : lin3xy2_lean.leanGives d xs h q D0 pm slotRear f ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 intro v. pose proof (guards_at D0 Lt Zero) as H. pose proof (proj2 (proj2 Szs)) as Bg.
 split;[exact (turn_end d r h q pm v slotRear Q (lin3xy1_one.fund_rect d r W xs h q _ R (lin3xy1_orbit.half2 _ _) eq_refl Q) (keep_u _) slot_turns)|]. split;[exact (keep_u _)|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (lin3xy2_lean.rok1 mg Mg) as (R0 & R1). exact (slot_saved D0 mg fr lo hi Lt Zero R0 R1 (lin3xy2_lean.floor_low d mg lo L1) L2).
 - intros [Z1|Sp] mg fr lo hi Mg Nf _ L1 L2;destruct (lin3xy2_lean.rok1 mg Mg) as (R0 & R1).
   + refine (slot_saved (S D0) mg fr lo hi ltac:(pose proof Lt as X;clear - X;lia) _ R0 R1 (lin3xy2_lean.floor_low d mg lo L1) L2). replace (S D0-1) with D0 by (clear;lia). exact Z1.
   + assert (Au:(11*4^Z.of_nat P<=2*AP P)%Z) by (rewrite Ep;exact (lin3yb1_four.room_ap ka i K7)).
     assert (T0:(0<=lin3e227_upper.tollL P)%Z) by (pose proof (lin3h78_wide.toll_form _ (proj1 Rg)) as Tf;destruct Szs as (_ & Sp1 & _);clear - Tf Sp1;lia).
     pose proof (lin3e766_growth.restart_visits d r (S i) u Viab El Ra Dur Marked money (D0-S u)) as (_ & _ & _ & Dg & _). replace (S u+(D0-S u)) with D0 in Dg by (pose proof Lt as X;clear - X;lia).
     exact (lin3xx7_law.gone_gen d r u D0 Bg Plain Ra Li ltac:(clear - U13;lia) Lt Clr (lin3xz0_layer.layers d r u D0 (S i) H) Sp (lin3xy2_lean.two_marks d r D0 ltac:(pose proof Lt as X;clear - X U13;lia) Au Sp) Dg T0
       slotRear _ mg fr lo hi (Read mg R0 R1) R0 R1 (Nf eq_refl) (lin3xy2_lean.floor_low d mg lo L1) L2).
Qed.
End One.
End lin3xz0_slot.

Module lin3xz7_kind.
(* A missed row of the line, from its slot. A row is given by its rectangle (as in lin3xz0_slot), its date by lin3xy9_clock.readyAt and
   lin3xz5_price.farAt only, 13 <= u, and one visit more fits (S u < pm).
   slot_gives : a turn (turnsTo), a reading at every margin (lin3xx7_law.slotRead) and the guards of the layers give lin3xy2_lean.leanGives: row end,
   keep, the walk at the deadline, and one date past it with marker 0 saved or spent.
   high_kind : 867 X <= 100 price, price < toll, any parity (the readings of lin3xz4_row; the distance to the toll by lin3xz5_price.deck_under). *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape
 lin3xy2_rows.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation spentMark := lin3exv_edge.spentMark.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Hypothesis K : 9<=ka.
Hypothesis I : i+5<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Q : q<=3.
Hypothesis Rdy : lin3xy9_clock.readyAt ka (S i) u.
Hypothesis Far : lin3xz5_price.farAt ka i u.
Hypothesis U13 : 13<=u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Viab := lin3xy2_lean.Vi d W xs h q R.
Let Rg := lin3xy2_lean.RA d W xs h q R.
Let Plain := lin3xy2_lean.Pl n i d W xs h q K El Ek Ep R.
Let Szs := lin3xy2_lean.sizes d W xs h q R.
Lemma marked : lin3e695_turn.markedFrom d r u.
Proof. exact (lin3i37_row.marked_age d r u (S i) (proj1 Viab) Co El (lin3xy9_clock.ready_age ka (S i) u _ Dh Rdy)). Qed.
Lemma durable : lin3e665_align.durable d r u. Proof. exact (lin3i37_row.durable_marked d r u (proj1 Viab) (proj1 Li) marked). Qed.
Lemma ready m : lin3e729_row.readyRow d r (S i) u m.
Proof. intros _. exact (conj Viab (conj El (conj Ra (conj durable (conj Li marked))))). Qed.
Lemma clear_up : lin3f56_lean.clearOK d r (S u).
Proof. exact (proj1 (lin3xy9_clock.ready_lean d r ka (S i) (S u) K7 ltac:(clear - I;lia) Ep El Ek Plain Ra (lin3xy9_clock.ready_up _ _ _ _ (Nat.le_succ_diag_r u) Rdy))). Qed.
Let Lt : S u<D0. Proof. pose proof Pm as A. pose proof Upm as B. clear - A B. lia. Qed.
Hypothesis Over : (AP P<y)%Z.
Lemma money : (dM d<y)%Z.
Proof. destruct Szs as (A & B & _). pose proof Mny as C. pose proof Over as D. clear - A B C D. lia. Qed.
Lemma keep_u o : keepM d r u pm (Some o).
Proof. split;[exact Upm|]. split;[exact Viab|]. split;[exact Ra|]. split;[exact Li|]. exact (lin3e766_growth.restart_visits d r (S i) u Viab El Ra durable marked money). Qed.
Lemma row_okay : lin3h97_row.rowOK d r (S u).
Proof.
 destruct (lin3f56_lean.lean_triple d r (S u) Plain Ra ltac:(pose proof U13 as U;clear - U;lia) clear_up) as (Hp & Hm & He). split;[pose proof (proj2 (proj2 Szs)) as B;pose proof U13 as U;clear - U B;lia|exact (conj Li (conj Hp (conj Hm He)))].
Qed.
Lemma mark_at m : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> 0<wideMarker d r (m-1).
Proof. intros Hm Z0. exact (lin3xy2_lean.mark_pos d xs m ltac:(pose proof U13 as U;clear - Hm U;lia) Z0). Qed.
(* From the slot to the row *)
Section Slot.
Variables (S0:list run->list run) (f:lin3f27_link.front).
Hypothesis Turn : turnsTo d r u S0.
Hypothesis Read : forall mg,lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3xx7_law.slotRead P mg f S0.
Hypothesis Guards : forall m,S u<m -> 0<wideMarker d r (m-1) -> lin3v13_scan.guardsV d r (S u) (u/2) (m-S u).
Lemma saved_at m mg fr lo hi : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u m+4<=lin3e714_train.limit P ->
 lin3xv4_link.walkB mg P (fr,3) (f,3) lo hi (rowGrow d r u m) 1 (fun T=>lin3e766_roll.afterPasses d r (S u) (u/2) m (S0 T)).
Proof.
 intros Hm Z0 R0 R1 L1 L2. pose proof (mark_at m Hm Z0) as Mk.
 exact (lin3xy4_walk.saved_gen d r u m (proj2 (proj2 Szs)) Plain row_okay Hm Mk (Guards m Hm Mk) S0 f mg fr lo hi (Read mg R0 R1) R0 R1 L1 L2).
Qed.
Theorem slot_gives : lin3xy2_lean.leanGives d xs h q D0 pm S0 f ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 intro v. pose proof (proj2 (proj2 Szs)) as Bg.
 split;[exact (turn_end d r h q pm v S0 Q (lin3xy1_one.fund_rect d r W xs h q _ R (lin3xy1_orbit.half2 _ _) eq_refl Q) (keep_u _) Turn)|]. split;[exact (keep_u _)|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (lin3xy2_lean.rok1 mg Mg) as (R0 & R1). exact (saved_at D0 mg fr lo hi Lt Zero R0 R1 (lin3xy2_lean.floor_low d mg lo L1) L2).
 - intros [Z1|Sp] mg fr lo hi Mg Nf _ L1 L2;destruct (lin3xy2_lean.rok1 mg Mg) as (R0 & R1).
   + refine (saved_at (S D0) mg fr lo hi ltac:(pose proof Lt as X;clear - X;lia) _ R0 R1 (lin3xy2_lean.floor_low d mg lo L1) L2). replace (S D0-1) with D0 by (clear;lia). exact Z1.
   + assert (Au:(11*4^Z.of_nat P<=2*AP P)%Z) by (rewrite Ep;exact (lin3yb1_four.room_ap ka i K7)).
     assert (T0:(0<=lin3e227_upper.tollL P)%Z) by (pose proof (lin3h78_wide.toll_form _ (proj1 Rg)) as Tf;destruct Szs as (_ & Sp1 & _);clear - Tf Sp1;lia).
     pose proof (lin3e766_growth.restart_visits d r (S i) u Viab El Ra durable marked money (D0-S u)) as (_ & _ & _ & Dg & _). replace (S u+(D0-S u)) with D0 in Dg by (pose proof Lt as X;clear - X;lia).
     exact (lin3xx7_law.gone_gen d r u D0 Bg Plain Ra Li ltac:(pose proof U13 as U;clear - U;lia) Lt clear_up (Guards D0 Lt (mark_at D0 Lt Zero)) Sp (lin3xy2_lean.two_marks d r D0 ltac:(pose proof Lt as X;pose proof U13 as U;clear - X U;lia) Au Sp) Dg T0
       S0 _ mg fr lo hi (Read mg R0 R1) R0 R1 (Nf eq_refl) (lin3xy2_lean.floor_low d mg lo L1) L2).
Qed.
End Slot.
(* From 8.67 X to the toll *)
Section High.
Hypothesis Hi : (867*4^Z.of_nat P<=100*y)%Z.
Hypothesis Un : (y<tollL P)%Z.
Lemma high_date m : S u<m -> 0<wideMarker d r (m-1) -> lin3xz4_row.highDate d r u m (S i) (lin3xz4_num.fr ka i).
Proof.
 intros Hm Mk. unfold lin3xz4_row.highDate. cbv zeta.
 split;[exact Rg|]. split;[exact Plain|]. split;[exact (lin3xy2_lean.Kp0 n i d K Ek)|]. split;[exact (ready m)|]. split;[exact Hm|]. split;[pose proof U13 as U;clear - U;lia|].
 split;[exact money|]. split;[exact Hi|]. split;[exact (lin3xz5_price.deck_under ka i d r u K7 I (proj1 Viab) El Ek Ep Far Un)|]. split;[rewrite Ep;exact (lin3xz5_price.line_floor ka i K7 I)|].
 split;[exact Mk|]. split;[exact (lin3xy2_lean.early n i d W xs h q K El Ek Ep R)|exact clear_up].
Qed.
Definition highSlot : list run->list run := lin3xv4_visit.leanSlot d y (returnFields d r u).
Lemma high_turns : turnsTo d r u highSlot.
Proof.
 pose proof (high_date D0 Lt (mark_at D0 Lt Zero)) as H.
 intros T z j G a b Rt EF. unfold highSlot. rewrite EF. pose proof Rt as (Pres & View & Tail). rewrite EF in View.
 pose proof (lin3e732_parent.clock_keep d r u z T Pres) as Old.
 assert (Room:lin3xv4_visit.lean_room P y G).
 { destruct (Nat.eq_dec (u mod 2) 0) as [E|O].
   - right. split;[|exact (conj (proj2 (proj2 Szs)) (lin3xz4_row.even_over _ _ _ _ _ _ H))].
     destruct (lin3xw4_visit.even_slot d r u ltac:(pose proof U13 as U;clear - U;lia) E) as (js & g & b' & E'). rewrite E' in EF. injection EF as _ <- _ _. reflexivity.
   - left. assert (O1:u mod 2=1) by (pose proof (Nat.mod_upper_bound u 2 ltac:(clear;lia)) as X;clear - X O;lia).
     destruct (lin3e766_view.odd_base d r u ltac:(pose proof U13 as U;clear - U;lia) O1) as (j1 & G1 & b1 & E1). rewrite E1 in EF. injection EF as _ _ <- _.
     destruct (lin3e766_turn.spare_room _ _ _ _ _ _ _ Viab Pres View) as [Mn Rm]. split;[exact Mn|clear - Rm;lia]. }
 exact (lin3xv4_visit.lean_turn d r u j G a b T Viab Ra durable Li marked (proj1 Old) Room (conj Over Un)).
Qed.
Theorem high_kind : lin3xy2_lean.leanGives d xs h q D0 pm highSlot (lin3xv4_link.leanFront u) ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 apply slot_gives;[exact high_turns| |].
 - intros mg R0 R1. exact (lin3xz4_row.slot_read _ _ _ _ _ _ (high_date D0 Lt (mark_at D0 Lt Zero)) mg R0 R1).
 - intros m Hm Mk. exact (lin3xz4_row.layers _ _ _ _ _ _ (high_date m Hm Mk)).
Qed.
End High.
End One.
End lin3xz7_kind.

Module lin3xz7_high.
(* The line's row law for a missed row from 8.67 X to its toll, over lin3yb1_kindA.
   topAt k m : 49 <= lU k m (k-5), the date of the top row; true at m = rootM k, k >= 9 (top_root). farRow k m i: one visit more fits: the date is two or
   more below the deadline, three or more for row two. row_kind : from rowFacts to lin3xz7_kind: any kind of missed row gives its law, whatever the flag
   b: marker 0 at the deadline may be saved or spent. high_law : row_miss, 867 X <= 100 price, any parity -> rowLaw n m b false i, both b. *)
Import lin3e221_loop lin3e41_tow lin3b2_rle.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Definition topAt (k m:nat) : Prop := 49<=lU k m (k-5).
Definition farRow (k m i:nat) : Prop := lU k m i+2<=lM k m i /\ (i=0 -> lU k m i+2<lM k m i).
Theorem top_root k : 9<=k -> topAt k (lin3yb1_own.rootM k).
Proof. intro K. destruct (lin3xy9_top.top_line k K) as (_ & _ & _ & _ & E & _). unfold topAt. rewrite E. apply le_n. Qed.
Lemma date_low k m i : i+5<=k -> topAt k m -> 13<=lU k m i.
Proof. intros I T. pose proof (lin3yb1_date.low_top k m T i I) as L. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as F. pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate)). lia. Qed.
(* what a kind of missed row must say, in the row's own numbers *)
Definition kindFor (n m i:nat) : Prop := forall (d:ldat) (W:Z) (xs:nat->Z) (h q D pm:nat),
 let ka:=level n in let u:=thirdDate h+q in u=lU ka m i -> D=lM ka m i ->
 9<=ka -> i+5<=ka -> dlam d=lin3e39_inst.lamT (S i) -> dkap d=lin3e39_inst.kapT ka (S i) -> dP d=lin3e38_lvl.PL ka (S (S i)) ->
 lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2) -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d -> dh d<=4*ka+20 -> (4*dM d<=4^Z.of_nat (dP d))%Z -> q<=3 ->
 lin3xy9_clock.readyAt ka (S i) u -> lin3xz5_price.farAt ka i u -> 13<=u -> (valueAt d (xs 0%nat) (D-1) 0<=AP (dP d))%Z -> S u<pm -> pm<=D<=S pm -> dh d=dh (lin3xu0_row.rD ka i) -> dc d=dc (lin3xu0_row.rD ka i) ->
 rowPrice d (xs 0%nat) u=lP ka i (lU ka m i) -> dP d=lSz ka i ->
 exists o f,lin3xy2_lean.leanGives d xs h q D pm o f ((valueAt d (xs 0%nat) D 0<=AP (dP d))%Z \/ lin3exv_edge.spentMark d (xs 0%nat) D).
Theorem row_kind n m b i : i+5<=level n -> topAt (level n) m -> farRow (level n) m i -> kindFor n m i -> lin3yb1_kindA.rowLaw n m b false i.
Proof.
 intros I5 Tp (Fr & F0) Kd d W xs pm F. unfold kindFor in Kd. cbv zeta in Kd. set (ka:=level n) in *. set (u:=lU ka m i) in *. set (D:=lM ka m i) in *.
 unfold lin3yb1_kindA.rowFacts in F. cbv zeta in F. fold ka in F. fold u in F. fold D in F.
 destruct F as ((K & _) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & _) & Zero & (Up & Pm) & _ & _ & (Fh & Fc) & Pd).
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). assert (Eu':thirdDate (thirdLength u)+lin3yb1_date.sl u=u) by (symmetry;exact Eu).
 assert (Upm:S u<pm) by (destruct i as [|j];[specialize (F0 eq_refl);(clear - D F0 Pm u;lia)|specialize (Pd ltac:(clear;lia));(clear - D F0 Fr Pd u;lia)]).
 assert (Pr:rowPrice d (xs 0) u=lP ka i u).
 { change (valueAt d (xs 0) u (u/2)=lP ka i u). exact (lin3yb1_rect.value_is ka i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 pose proof (Kd d W xs (thirdLength u) (lin3yb1_date.sl u) D pm) as G. rewrite Eu' in G.
 destruct (G eq_refl eq_refl K I5 El Ek Ep R Ra Li Co Dh Mny Q (lin3xy9_clock.line_ready ka m i ltac:(clear - K ka;lia) I5 Tp) (lin3xz5_price.date_far ka m i ltac:(clear - K ka;lia) I5 Tp) (date_low ka m i I5 Tp) Zero Upm Pm Fh Fc Pr Ep) as (o & f & Gv).
 destruct (Gv (lin3e729_caller.returnFields d (xs 0) u)) as (A & B & C & E). rewrite Eu' in A,B,C,E.
 exists u,(lin3e729_caller.returnFields d (xs 0) u),(Some o),(fun _:lin3f27_link.front=>f). split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[intros _ Mk _;exact (E Mk)|]. split;[(clear - D F0 Fr u;lia)|discriminate].
Qed.
Theorem high_law n m b i : i+5<=level n -> topAt (level n) m -> farRow (level n) m i -> lin3yb1_kind.row_miss (level n) m i ->
 (867*4^Z.of_nat (lSz (level n) i)<=100*lP (level n) i (lU (level n) m i))%Z -> lin3yb1_kindA.rowLaw n m b false i.
Proof.
 intros I5 Tp Fr (_ & Lo & Un) Hi. apply row_kind;[exact I5|exact Tp|exact Fr|].
 intros d W xs h q D pm ka u _ _ K I El Ek Ep R Ra Li Co Dh Mny Q Rd Fa U13 Zero Upm Pm _ _ Pr Sz. subst ka. rewrite <-Pr,<-Sz in Lo,Un,Hi.
 do 2 eexists. exact (lin3xz7_kind.high_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q Rd Fa U13 Zero Upm Pm Lo Hi Un).
Qed.
End lin3xz7_high.

Module lin3yb1_tied.
(* A tied row that pays, visited once more and read one date later, for any row (d, r) with its rectangle (date u = deadline u, then deadline S u).
   raiseM : what a row above a carrying row owes: from its runs at deadline m one visit gives its runs at deadline S m. keep_raise : a kept row does
   (lin3xy2_tape.visited_keepM; it asks a date before m). tied_raise : a tied row that pays does as well (lin3e771_retry.retry_more). tied_saved : the
   reading with marker 0 saved at u; tied_spent : with marker 0 gone at u (lin3xz2_tie.tied_gone); tied_link : both, as lin3xy2_rows.linkM. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Local Open Scope nat_scope.
Local Notation runM := lin3xy2_tape.runM.
Local Notation runsZ := lin3e20_zone.runsZ.
Local Notation rowIn := lin3e570_row.rowIn.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Lemma toll_nn k i : 7<=k -> (0<=lin3e227_upper.tollL (lin3e38_lvl.PL k (S i)))%Z.
Proof. intro K. pose proof (lin3h78_wide.toll_form _ (lin3e38_lvl.regPL k (S i) ltac:(lia))) as F. pose proof (lin3w11_rows.size_pow _ (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia)))) as S. lia. Qed.
Definition raiseM (d:ldat) (r:Z) (u m:nat) v o : Prop := forall T,exists w T',lin3e672_lean.walks (dP d) (rowIn d r m) [] (runM d r u m v o T) w T' /\ runsZ (dP d) w T'=runM d r u (S m) v o T.
Theorem keep_raise d r u m v o : lin3xy2_tape.keepM d r u m o -> raiseM d r u m v o.
Proof. intros K T. exact (lin3xy2_tape.visited_keepM d r u m v o T K). Qed.
Section Tied.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q:nat).
Local Notation r := (xs 0).
Local Notation u := (lin3e565_seed.thirdDate h+q).
Local Notation v := (lin3i38_kept.cutFields d r h q).
Hypothesis K : 7<=k.
Hypothesis I : i<=k.
Hypothesis El : dlam d=lin3e39_inst.lamT i.
Hypothesis Ek : dkap d=lin3e39_inst.kapT k i.
Hypothesis Ep : dP d=lin3e38_lvl.PL k (S i).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Q : q<=3.
Hypothesis Age : S (dh d)<=lin3e579_speed.speed i*(u-u/2).
Hypothesis Bg : lin3yb7_ready.dateOK k i u.
Hypothesis Tl : (lin3e227_upper.tollL (dP d)<=lin3e570_row.rowPrice d r u)%Z.
Let H2 := lin3xy1_orbit.half2 h q.
Lemma ret_v : lin3e729_caller.returnFields d r u=v.
Proof. exact (lin3i49_form.ret_cut d r h q ltac:(lia)). Qed.
Lemma old_ok : forall a,a<u -> (lin3e570_row.rowPrice d r a<=dM d)%Z.
Proof.
 intros a A. apply (lin3e570_block.price_bounds d r a). apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold lin3e565_seed.thirdDate in A;[clear - A;lia|].
 apply Nat.Div0.div_le_mono. clear - A. lia.
Qed.
Lemma facts : lin3e664_prefix.viable d r /\ lin3e665_align.durable d r u /\ lin3e695_turn.markedFrom d r u /\ lin3e663_drift.forced d r u.
Proof.
 pose proof (lin3i37_row.rect_viable d W xs _ _ R) as V. pose proof (lin3i37_row.marked_age d r u i (proj1 V) Co El Age) as M.
 destruct (lin3i37_row.turn_atoms d r u i V Ra El Li M Tl) as (F & Fo & Du & _). exact (conj V (conj Du (conj M Fo))).
Qed.
Theorem tied_raise : raiseM d r u u v None.
Proof.
 destruct facts as (V & Du & Mk & Fo). intro T.
 assert (Rdy:lin3e729_row.readyRow d r i u (S u)) by (intros _;exact (conj V (conj El (conj Ra (conj Du (conj Li Mk)))))).
 assert (St:lin3e647_price.priceStop d r (S u) u).
 { split;[lia|]. split;[right|exact old_ok]. destruct Ra as (_ & _ & _ & A & B & _). clear - A B Tl. lia. }
 pose proof (lin3e771_retry.retry_more d r i u u T St Rdy (le_n _) Tl) as Wk.
 assert (E:forall m,lin3e766_view.retryRow d r u m T=runM d r u m v None T).
 { intro m. unfold lin3e766_view.retryRow,lin3e766_roll.returnedRuns. cbv zeta. rewrite (proj2 (Z.ltb_ge _ _) Tl),Bool.andb_false_r,ret_v. reflexivity. }
 rewrite !E in Wk. eexists. exists (runM d r u (S u) v None T). split;[exact Wk|reflexivity].
Qed.
Lemma Pl : lin3e725_tag.plainRow d r.
Proof. split;[exact (lin3i37_row.rect_viable _ _ _ _ _ R)|]. split;[rewrite Ep;apply lin3i43_rows.pl_mod|]. intro y. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i (PeanoNat.Nat.lt_le_incl _ _ K) y). Qed.
Lemma rok1 mg : (1<=mg)%Z -> lin3f10_guard.rOK mg /\ lin3f10_guard.rOK (mg+1). Proof. unfold lin3f10_guard.rOK. lia. Qed.
Theorem tied_saved mg fr : (1<=mg)%Z -> (lin3e573_order.valueAt d r u 0<=lin3e9_unit.AP (dP d))%Z -> lin3xt0_tall.linkAt mg (d,r,u,S u,v) (fr,3) (lin3x12_guard.cutFront q,3).
Proof.
 intros Mg Sv. destruct (rok1 mg Mg) as (R0 & R1).
 refine (lin3xy1_row.line_tall k i d W xs h q _ K El Ek Ep R H2 (S u) mg fr I Q Ra Li Co Age Tl (Nat.lt_succ_diag_r _) _ Bg R0 R1). replace (S u-1) with u by lia. exact Sv.
Qed.
Theorem tied_spent mg fr lo hi : (1<=mg)%Z -> fr<>lin3f27_link.FV -> lin3exv_edge.spentMark d r u -> Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+rowGrow d r u (S u)+4<=lin3e714_train.limit (dP d) ->
 lin3xv4_link.walkB mg (dP d) (fr,3) (lin3x12_guard.cutFront q,3) lo hi (rowGrow d r u (S u)) 1 (runM d r u (S u) v None).
Proof.
 intros Mg Nf Sp Lo Hi. destruct (rok1 mg Mg) as (R0 & R1). destruct facts as (V & Du & Mk & Fo). pose proof Pl as P0.
 destruct (lin3yb7_ready.date_lean d r k i u K I Ep El Ek P0 Ra Bg) as (Cl & HA & HB & HC).
 assert (Big:976<=dP d) by (rewrite Ep;exact (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia)))).
 assert (HK:u/2<=S ((8+4*h+q)/2)).
 { unfold lin3e565_seed.thirdDate. replace (9+4*h+q) with (S (8+4*h+q)) by lia. generalize (8+4*h+q). intro a. pose proof (Nat.div_mod_eq (S a) 2). pose proof (Nat.div_mod_eq a 2). pose proof (Nat.mod_upper_bound a 2). lia. }
 pose proof (lin3i43_cut.rect_prices d W xs _ _ R Ra u (proj1 (proj2 P0)) (proj2 (proj2 P0)) ltac:(pose proof (proj1 Bg) as B13;clear - B13;lia) ltac:(unfold lin3e565_seed.thirdDate;clear;lia) HK) as Pf.
 pose proof (lin3e716_turn.digits_from d r i u V El Mk Fo u (le_n _)) as Dg.
 assert (C1:1<u/2) by (apply (Nat.div_le_lower_bound u 2 2);[clear;lia|pose proof (proj1 Bg) as B13;clear - B13;lia]).
 assert (T0:(0<=lin3e227_upper.tollL (dP d))%Z) by (rewrite Ep;exact (toll_nn k i K)).
 pose proof (lin3xy1_row.front_cut k i d W xs h q _ K El Ek Ep R H2 (S u) (lin3f27_link.FE,3) Q (Nat.lt_succ_diag_r _)) as Fr.
 unfold lin3i42_link.rowFrontG in Fr. replace (S u-u) with 1 in Fr by (clear;lia). cbn [lin3i42_link.midG] in Fr.
 assert (P128:128<=dP d) by (clear - Big;lia). rewrite <-Fr.
 exact (lin3xz2_tie.tied_gone d r u v mg fr lo hi R0 R1 Big P0 (conj P128 (conj Li (conj HA (conj HB HC)))) Cl Dg Pf C1 T0 Sp
  (lin3xy1_row.slot_any k i d W xs h q _ K El Ek Ep R H2 Q) Nf Lo Hi).
Qed.
Theorem tied_link m0 : (lin3e573_order.valueAt d r u 0<=lin3e9_unit.AP (dP d))%Z \/ lin3exv_edge.spentMark d r u -> Pnx (dP d)+39+rowGrow d r u (S u)+4<=lin3e714_train.limit (dP d) ->
 lin3xy2_rows.linkM true d r u m0 (S u) v None (fun _=>lin3x12_guard.cutFront q).
Proof.
 intros [Sv|Sp] Rm.
 - apply lin3xy2_rows.link_plain;[|exact Rm]. intros mg fr Mg _ _. right;right. exact (tied_saved mg fr Mg Sv).
 - intros mg fr lo hi Mg Nf _ Lo Hi. apply tied_spent;[exact Mg|exact (Nf eq_refl)|exact Sp|clear - Lo;lia|exact Hi].
Qed.
End Tied.
End lin3yb1_tied.
