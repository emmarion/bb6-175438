From L3 Require lin3e20_zone lin3e213_train lin3e221_loop lin3e223_place lin3e227_upper lin3e229_hit lin3e257_div lin3e271_full lin3e27_geo lin3e288_class lin3e288_reserve lin3e28_cert lin3e297_interval lin3e297_threshold lin3e299_loose lin3e302_pure lin3e34_tr lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e42_fast lin3e508_dist lin3e514_deficit lin3e525_tick lin3e526_scan lin3e558_action lin3e560_gap lin3e93_sweep lin3ex6u_c_h22_four lin3ex6u_c_h22_general lin3ex6u_c_h22_values lin3ex6u_c_h24_two lin3ex6u_c_h30_ladder lin3ex6u_c_h31_full lin3ex6u_c_x06_w_h22_four lin3ex6u_c_x06_w_h30_seg lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3h17_limit lin3h20_admt lin3h22_four lin3h22_general lin3h22_rises lin3h22_values lin3h24_nine lin3h24_row lin3h28_place lin3h30_ladder lin3h31_birth lin3h31_full lin3i28_link lin3x03_pay lin3x15_pay lin3x21_hit lin3x21_row.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e28_cert lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e560_gap lin3h17_limit lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e526_scan lin3e558_action lin3e288_class lin3e288_reserve lin3e229_hit lin3e42_fast lin3h22_four lin3h24_row lin3h24_nine lin3h30_ladder lin3e40_l3 lin3e39_inst lin3e508_dist lin3e271_full lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3e525_tick lin3h22_values lin3h22_rises lin3h22_general lin3h31_full lin3h28_place lin3e297_interval lin3e297_threshold lin3e299_loose lin3e213_train lin3e227_upper lin3e257_div lin3h31_birth lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e42_fast lin3h31_full lin3e229_hit.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3e525_tick lin3h22_values lin3h22_rises lin3h22_general lin3h24_row lin3h24_nine lin3h31_full lin3h28_place lin3e297_interval lin3e297_threshold lin3e299_loose lin3e213_train lin3e227_upper lin3e257_div lin3h31_birth.
Local Open Scope Z_scope.
Local Opaque kap2K due lin3e257_exit.exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged hold lin3h24_two.ownOf lin3h24_two.keep save train_cost hitValue token bill lin3e230_cost.thirdGap tollL.
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem carries_at ka j tok p :
 let C:=upstairs ka in
 (9<=ka<=ka)%nat -> lin3x21_hit.hitCert ka 2 1 j ->
 (2*C+6<=p)%nat -> (p+4<=4*C+9)%nat -> strongPrice p tok ->
 carries (d3K ka j j 0) [] (rowTwoState ka tok) [] (@amountAt true ka 4).
Proof.
 intros C K Cert HP HQ [Lo Hi].
 assert (S2:(lin3x15_pay.anyDate ka 2)%nat) by (exact I).
 pose proof (lin3h17_limit.origin_small ka 48 ltac:(lia) ltac:(lia)) as H48.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 assert (PL:forall Q, (Q<=48)%nat -> @rootLimit true ka Q)
   by (intros Q HQ0;exact (@lin3h17_e546_cut.prior_limit true ka Q 48 ltac:(lia) HQ0 H48)).
 set (x1:=@amountAt true ka 1). set (x2:=@amountAt true ka 2). set (x3:=@amountAt true ka 3). set (x4:=@amountAt true ka 4).
 set (b:=4*x2-3*x1). set (c:=4*x3-3*x2). set (G:=N.of_nat (tok-2)).
 set (e:=d3K ka j j 0).
 assert (D:LvD e) by exact (lvg3_T ka ltac:(lia)).
 assert (R:RegA C) by exact (regA_PL ka 2 ltac:(lia)).
 pose proof (max_width _ D) as MW. change (4*M3K ka<=4^Z.of_nat C) in MW.
 assert (L0:0<=lo3K ka) by (destruct D as (_ & _ & _ & X & _);exact X).
 assert (V:forall v, @lin3ex6u_c_h22_general.goodValue true ka 6 v -> lo3K ka<=v<=M3K ka)
   by (intros v Gv;exact (proj1 (@lin3ex6u_c_h22_general.value_tests_at true ka 6 v ltac:(lia) S2 (PL (4*6+24)%nat ltac:(lia)) Hd Gv))).
 pose proof (V _ (@lin3ex6u_c_h22_general.amount_good true ka 6 1 ltac:(lia) S2 ltac:(lia) (PL (4*S (S 1)+3)%nat ltac:(lia)))) as B1. fold x1 in B1.
 pose proof (V _ (@lin3ex6u_c_h22_four.mixed_good true ka 6 1 ltac:(lia) S2 ltac:(lia) (PL (4*S (S (S 1))+3)%nat ltac:(lia)))) as Bb. fold x1 x2 b in Bb.
 pose proof (V _ (@lin3ex6u_c_h22_four.mixed_good true ka 6 2 ltac:(lia) S2 ltac:(lia) (PL (4*S (S (S 2))+3)%nat ltac:(lia)))) as Bc. fold x2 x3 c in Bc.
 destruct (lin3ex6u_c_x06_w_h22_four.origin_fourth ka ltac:(lia)) as (Bu & El & Mt). fold x2 x3 x4 c in Bu,El,Mt.
 change (dP (d3K ka 0 0 0)) with C in El,Mt.
 set (d:=4*(4*x4-3*x3)-3*c) in *.
 assert (Bd:lo3K ka<=d<=M3K ka).
 { destruct Bu as (_ & _ & (_ & Fa)). change (dP (d3K ka 0 0 0)) with C in Fa. rewrite newL_two in Fa.
   inversion Fa as [|? ? _ Fb]. inversion Fb as [|? ? _ Fc]. inversion Fc as [|? ? Fd _]. exact (proj1 Fd). }
 pose proof (@lin3ex6u_c_h22_values.mixed_value true ka 1 ltac:(lia) S2 (PL (4*S (S (S 1))+3)%nat ltac:(lia))) as Mb. fold x1 x2 b in Mb.
 pose proof (@lin3ex6u_c_h22_values.mixed_value true ka 2 ltac:(lia) S2 (PL (4*S (S (S 2))+3)%nat ltac:(lia))) as Mc. fold x2 x3 c in Mc.
 pose proof (@lin3ex6u_c_h22_values.mixed_value true ka 3 ltac:(lia) S2 (PL (4*S (S (S 3))+3)%nat ltac:(lia))) as M34. fold x3 x4 in M34.
 pose proof (@lin3ex6u_c_h24_two.mass_sign true ka ltac:(lia) S2 (PL 40%nat ltac:(lia))) as Ms.
 assert (O:b<=d).
 { pose proof lam3_ge as Lg. pose proof (wt_quad 3) as Q3. pose proof (wt_pos 1). pose proof (wt_pos 2). pose proof (wt_pos 3).
   apply (Z.mul_le_mono_pos_l _ _ (lam3-1));[lia|].
   assert (Md:vL lam3 (kap3K ka) d=4*vL lam3 (kap3K ka) (4*x4-3*x3)-3*vL lam3 (kap3K ka) c) by (unfold d,vL;ring).
   rewrite M34,Mc in Md. unfold vL in Mb at 1. unfold vL in Md at 1.
   match type of Ms with 0<= ?f0 * ?m0 => revert Mb Md Ms;generalize m0;generalize f0 end. intros f m Mb Md Ms.
   assert (X:0<=(16*wt 4-24*wt 3+5*wt 2+3*wt 1)*(f*m)) by (apply Z.mul_nonneg_nonneg;[lia|exact Ms]).
   replace ((lam3-1)*d) with ((lam3-1)*d+kap3K ka-kap3K ka) by ring. rewrite Md.
   replace ((lam3-1)*b) with ((lam3-1)*b+kap3K ka-kap3K ka) by ring. rewrite Mb.
   apply Z.le_0_sub. match goal with |- 0 <= ?e0 => replace e0 with ((16*wt 4-24*wt 3+5*wt 2+3*wt 1)*(f*m)) by ring end. exact X. }
 assert (P2:(2<=C)%nat) by (unfold C,upstairs,Pnx;lia).
 pose proof (hit_bounds C b c d P2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) O ltac:(lia)) as Y0.
 assert (W:winC (2*S C+2) j j 0 (Z.to_N (hitY C b c d) mod 4^N.of_nat (S j))=true).
 { exact (lin3x21_row.hit_mixed ka 1 j b c d Cert Mb Mc Y0). }
 assert (Sc:scanned e x4 [x3;c]).
 { split;[exact Bu|]. split;[change (dP e) with C;change (dD0 e) with (dD0 (d3K ka 0 0 0));rewrite El;exact Mt|].
   change (dP e) with C. rewrite El. unfold e. rewrite (lin3h24_nine.outR_three ka j j 0 x4 (length [x3;c])). cbn [length]. symmetry.
   exact (@lin3ex6u_c_h24_two.out_two true ka ltac:(lia) S2 (PL (4*S (S 4)+3)%nat ltac:(lia))). }
 assert (Ri:rich C G).
 { unfold rich,G. rewrite nat_N_Z.
   pose proof (quad_le (S (S (S (S (S (S (S (C+C)))))))) (S p) ltac:(lia)) as A.
   rewrite !fourS,quad_plus in A. pose proof (quad_pos C) as B.
   assert (X:1<=p4 C*p4 C) by (apply (Z.mul_le_mono_nonneg 1 _ 1);lia).
   rewrite fourS in Lo. revert A X Lo. generalize (p4 C*p4 C). generalize (p4 p). clear. intros a q A X Lo. lia. }
 pose proof (second_full e G x1 b c x4 [x3;c] D R Sc Ri) as SF. cbv zeta in SF. change (dP e) with C in SF. rewrite El in SF.
 destruct (SF ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) O ltac:(lia) W) as (Fu & Sh).
 change (dP e) with C in Fu,Sh.
 unfold rowTwoState. fold C x1 x2 x3 b c G. cbn [carries]. split;[reflexivity|]. split;[exact Fu|].
 split;[unfold C,upstairs,Pnx;change (dP e) with (Pnx (upperP ka));unfold Pnx;lia|].
 change (dP e) with C. rewrite El. apply (short_last C G x1 b _ _ R);[lia|lia|lia|exact Sh|].
 unfold G. rewrite nat_N_Z.
 pose proof (quad_le (p+4) (S (Pnx C)) ltac:(unfold Pnx;lia)) as A. rewrite quad_plus in A. change (p4 4) with 256 in A.
 pose proof (quad_le C p ltac:(lia)) as A2. rewrite <-p4_eq in MW. pose proof (quad_pos C) as Qp.
 revert A A2 Hi MW Qp. destruct B1 as [_ B1]. revert B1. generalize (M3K ka),(p4 p),(p4 C),(p4 (S (Pnx C))). clear. intros. lia.
Qed.
Theorem ladder_fullJ ka j u rs G :
 let C:=upstairs ka in
 let x1:=am ka (S u) in let x2:=am ka (S (S u)) in let x3:=am ka (S (S (S u))) in let x4:=am ka (S (S (S (S u)))) in
 let rs1:=newL C x1 rs in let a:=lastPaid C x1 rs in
 let rs2:=removelast (newL C x2 rs1) in let b:=lastPaid C x2 rs1 in
 let rs3:=newL C x3 rs2 in let c:=lastPaid C x3 rs2 in
 (9<=ka<=ka)%nat -> lin3x21_hit.hitCert ka (S (S u)) (S (length rs)) j -> lad ka u 0 rs -> (3*length rs<=2*u+2)%nat -> (4*(u+length rs+6)+24<=811)%nat ->
 rich C G ->
 fullRow (d3K ka j j 0) x4 rs3 (train_cost C b c) (save C G a b) /\
 4*hitValue C (lastPaid C x4 rs3) (Z.of_N (train_cost C b c))<=p4 (2*S C+2) /\
 0<=a<=M3K ka /\ 0<=b<=M3K ka /\ 0<=lastPaid C x4 rs3<=M3K ka /\
 lad ka (S (S (S (S u)))) 0 (newL C x4 rs3) /\ length rs3=S (S (length rs)).
Proof.
 intros C x1 x2 x3 x4 rs1 a rs2 b rs3 c K Cert L Hn0 HU Ri. assert (Hn:(length rs<=S u)%nat) by lia.
 set (U:=(u+length rs+6)%nat) in *. assert (EU:U=(u+length rs+6)%nat) by reflexivity.
 assert (S2:(lin3x15_pay.anyDate ka 2)%nat) by (exact I).
 pose proof (lin3h17_limit.origin_small ka (4*U+24) ltac:(lia) ltac:(lia)) as H.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 assert (K7:(7<=ka<=ka)%nat) by lia.
 assert (PL:forall Q, (Q<=811)%nat -> @rootLimit true ka Q) by (intros Q HQ;exact (lin3h17_limit.origin_small ka Q ltac:(lia) HQ)).
 assert (A1:mass ka (wt (S u)) x1) by exact (@lin3ex6u_c_h22_values.amount_value true ka (S u) ltac:(lia) S2 (PL (4*S (S (S u))+3)%nat ltac:(lia))).
 assert (A2:mass ka (wt (S (S u))) x2) by exact (@lin3ex6u_c_h22_values.amount_value true ka (S (S u)) ltac:(lia) S2 (PL (4*S (S (S (S u)))+3)%nat ltac:(lia))).
 assert (A3:mass ka (wt (S (S (S u)))) x3) by exact (@lin3ex6u_c_h22_values.amount_value true ka (S (S (S u))) ltac:(lia) S2 (PL (4*S (S (S (S (S u))))+3)%nat ltac:(lia))).
 assert (A4:mass ka (wt (S (S (S (S u))))) x4) by exact (@lin3ex6u_c_h22_values.amount_value true ka (S (S (S (S u)))) ltac:(lia) S2 (PL (4*S (S (S (S (S (S u)))))+3)%nat ltac:(lia))).
 assert (L1:lad ka (S u) 0 rs1) by exact (@ladder_new true ka u C x1 rs Hn A1 L).
 assert (N1:length rs1=S (length rs)) by apply newL_length.
 assert (L2':lad ka (S (S u)) 0 (newL C x2 rs1)) by (apply ladder_new;[lia|exact A2|exact L1]).
 assert (N2':length (newL C x2 rs1)=S (S (length rs))) by (rewrite newL_length,N1;reflexivity).
 assert (L2:lad ka (S (S u)) 0 rs2) by exact (@ladder_cut true _ _ _ _ L2').
 assert (N2:length rs2=S (length rs)) by (unfold rs2;rewrite cut_length,N2';lia).
 assert (L3:lad ka (S (S (S u))) 0 rs3) by (apply ladder_new;[lia|exact A3|exact L2]).
 assert (N3:length rs3=S (S (length rs))) by (unfold rs3;rewrite newL_length,N2;reflexivity).
 assert (L4:lad ka (S (S (S (S u)))) 0 (newL C x4 rs3)) by (apply ladder_new;[lia|exact A4|exact L3]).
 assert (N4:length (newL C x4 rs3)=S (S (S (length rs)))) by (rewrite newL_length,N3;reflexivity).
 pose proof (@lin3ex6u_c_h30_ladder.ladder_good true ka U _ rs1 0 L1 ltac:(lia) ltac:(lia)) as F1.
 pose proof (@lin3ex6u_c_h30_ladder.ladder_good true ka U _ _ 0 L2' ltac:(lia) ltac:(lia)) as F2'.
 pose proof (@lin3ex6u_c_h30_ladder.ladder_good true ka U _ rs3 0 L3 ltac:(lia) ltac:(lia)) as F3.
 pose proof (@lin3ex6u_c_h30_ladder.ladder_good true ka U _ _ 0 L4 ltac:(lia) ltac:(lia)) as F4.
 pose proof (fun v => @lin3ex6u_c_h22_general.value_tests_at true ka U v K7 S2 H Hd) as V.
 set (d:=lastPaid C x4 rs3).
 pose proof (V _ (proj1 (Forall_forall _ _) F1 _ (newL_last C x1 rs))) as (Ba & _). fold a in Ba.
 pose proof (V _ (proj1 (Forall_forall _ _) F2' _ (newL_last C x2 rs1))) as (Bb & _). fold b in Bb.
 pose proof (V _ (proj1 (Forall_forall _ _) F3 _ (newL_last C x3 rs2))) as (Bc & _). fold c in Bc.
 pose proof (V _ (proj1 (Forall_forall _ _) F4 _ (newL_last C x4 rs3))) as (Bd & _ & Mt). fold d in Bd,Mt.
 pose proof (@paid_mass ka (S u) C x2 rs1 ltac:(lia) A2 L1) as Mb. fold b in Mb. rewrite N1 in Mb.
 pose proof (@paid_mass ka (S (S u)) C x3 rs2 ltac:(lia) A3 L2) as Mc. fold c in Mc. rewrite N2 in Mc.
 pose proof (@paid_mass ka (S (S (S u))) C x4 rs3 ltac:(lia) A4 L3) as Md. fold d in Md. rewrite N3 in Md.
 set (e:=d3K ka j j 0).
 assert (D:LvD e) by exact (lvg3_T ka ltac:(lia)).
 assert (R:RegA C) by exact (regA_PL ka 2 ltac:(lia)).
 pose proof (max_width _ D) as MW. change (4*M3K ka<=4^Z.of_nat C) in MW.
 assert (L0:0<=lo3K ka) by (destruct D as (_ & _ & _ & X & _);exact X).
 assert (O:b<=d).
 { apply (lin3ex6u_c_h31_full.mass_le ka _ _ b d ltac:(lia) S2 (PL 40%nat ltac:(lia)) Mb Md). apply coef_order;lia. }
 assert (P2:(2<=C)%nat) by (unfold C,upstairs,Pnx;lia).
 pose proof (hit_bounds C b c d P2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) O ltac:(lia)) as Y0.
 assert (W:winC (2*S C+2) j j 0 (Z.to_N (hitY C b c d) mod 4^N.of_nat (S j))=true).
 { exact (lin3x21_row.hit_coef ka (S (S u)) (S (length rs)) j b c d Cert ltac:(clear - Hn0;lia) Mb Mc Y0). }
 assert (Sc:scanned e x4 rs3).
 { split;[exact (@lin3ex6u_c_h30_ladder.good_budgeted true ka U x4 rs3 K7 S2 H Hd F3 F4)|].
   split;[exact Mt|].
   change (dP e) with C. fold d. unfold e. rewrite (lin3h24_nine.outR_three ka j j 0 x4 (length rs3)). symmetry.
   apply (exit_alg lam3 (kap3K ka) x4 d (length rs3)
     (factor (upperP ka) lam2*(wt (S (S (S (S u)))-length rs3)*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0))) lam3_ge).
   - rewrite A4. replace (S (S (S (S u)))) with ((S (S (S (S u)))-length rs3)+length rs3)%nat at 1 by lia.
     rewrite wt_add. apply alg_move.
   - rewrite Md. rewrite <-N3. unfold coefAt. apply alg_move. }
 pose proof (second_full e G a b c x4 rs3 D R Sc Ri) as SF. cbv zeta in SF. change (dP e) with C in SF. fold d in SF.
 destruct (SF ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) O ltac:(lia) W) as (Fu & Sh).
 split;[exact Fu|]. split;[exact Sh|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[exact L4|exact N3].
Qed.
Theorem birth_statesJ ka j u rs G :
 let C:=upstairs ka in
 let x1:=am ka (S u) in let x2:=am ka (S (S u)) in let x3:=am ka (S (S (S u))) in let x4:=am ka (S (S (S (S u)))) in
 let rs1:=newL C x1 rs in let a:=lastPaid C x1 rs in
 let rs2:=removelast (newL C x2 rs1) in let b:=lastPaid C x2 rs1 in
 let rs3:=newL C x3 rs2 in let c:=lastPaid C x3 rs2 in
 let g:=train_cost C b c in let gf:=save C G a b in let d:=lastPaid C x4 rs3 in
 let rs4:=removelast (newL C x4 rs3) in let G4:=(Z.to_N (token C d g)-2)%N in let v:=further C d g gf in
 (9<=ka<=ka)%nat -> lin3x21_hit.hitCert ka (S (S u)) (S (length rs)) j -> lad ka u 0 rs -> (3*length rs<=2*u+2)%nat -> (4*(u+length rs+6)+24<=811)%nat ->
 rich C G -> readyGap (d3K ka 0 0 0) (rs3,sixGap C,Some g,Some gf) ->
 tollL (Pnx C)+9*p4 (S (Pnx C))<=Z.of_N G ->
 Rise C x4 [lvOf C (rs3,sixGap C,Some g,Some gf)] [lvOf C (rs4,G4,None,None);lin3e299_loose.loose (Pnx C) v] /\
 readyGap (d3K ka 0 0 0) (rs4,G4,None,None) /\ rich C G4 /\
 lad ka (S (S (S (S u)))) 0 rs4 /\ length rs4=S (S (length rs)) /\
 Z.of_N G-9*p4 (S (Pnx C))<=v<=Z.of_N G+4*M3K ka.
Proof.
 intros C x1 x2 x3 x4 rs1 a rs2 b rs3 c g gf d rs4 G4 v K Cert L Hn HU Ri Rd HG.
 destruct (ladder_fullJ ka j u rs G K Cert L Hn HU Ri) as (Fu & Sh & Ba & Bb & Bd & L4 & N3).
 fold C x1 x2 x3 x4 rs1 a rs2 b rs3 c in Fu,Sh,Ba,Bb,Bd,L4,N3. fold g gf in Fu,Sh. fold d in Sh,Bd.
 set (e:=d3K ka j j 0) in *.
 assert (D:LvD e) by exact (lvg3_T ka ltac:(lia)).
 assert (R:RegA C) by exact (regA_PL ka 2 ltac:(lia)).
 pose proof (max_width _ D) as MW. change (4*M3K ka<=4^Z.of_nat C) in MW.
 destruct Fu as (Sc & G41 & En). destruct Sc as (Bu & Mt & _).
 change (dP e) with C in Mt,En. fold d in Mt,En.
 destruct En as (La & T0 & T2 & B0). change (dP e) with C in T0,T2,B0. change (dM e) with (M3K ka) in B0.
 assert (B4:4*b<=4^Z.of_nat C) by lia.
 pose proof (issue_limits e G a b d g R (proj1 Ba) (proj1 Bb) B4 (lands_landing _ _ _ La)) as I.
 cbv zeta in I. change (dP e) with C in I. fold gf in I. fold (further C d g gf) in I. fold v in I.
 split.
 - exact (birth_top e x4 rs3 g gf Bu Rd Mt (conj La (conj T0 (conj T2 B0))) ltac:(change (dP e) with C;fold d;fold v;lia)
     ltac:(change (dP e) with C;fold d;fold v;pose proof (costs_positive (Pnx C) (proj2 (proj2 R)));pose proof (four_pos (S (Pnx C)));lia)).
 - split.
   { change (lin3e34_tr.B0of C (M3K ka)<=Z.of_N G4). unfold G4. lia. }
   split.
   { destruct La as (_ & La2 & _). exact (rich_return C d g R ltac:(lia) La2). }
   split;[exact (@ladder_cut true _ _ _ _ L4)|].
   split;[unfold rs4;rewrite cut_length,newL_length,N3;lia|lia].
Qed.
Theorem carry_law n : (9<=level n<=level n)%nat -> exists j, lin3i28_link.carryLaw n j j 0.
Proof.
 intro K. destruct (lin3x21_hit.hit_cert (level n) 2 1 ltac:(clear - K;lia) ltac:(clear;lia)) as [j Cert]. exists j. intros tok p HP HQ Pr.
 exact (carries_at (level n) j tok p K Cert HP HQ Pr).
Qed.
Theorem birth_law n : (9<=level n<=level n)%nat -> lin3i28_link.birthLaw n.
Proof.
 intros K G. destruct (lin3x21_hit.hit_cert (level n) 6 3 ltac:(clear - K;lia) ltac:(clear;lia)) as [j Cert]. cbv zeta. intros Ri Rd HG.
 refine (birth_statesJ (level n) j 4 _ G K _
   (lin3ex6u_c_x06_w_h30_seg.after_ladder (level n) ltac:(lia)) _ _ Ri Rd HG);[exact Cert|cbn [length];lia|cbn [length];lia].
Qed.
