(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_h81_walk
 e246_to_i25_sizes e267_to_e581_range e272_to_e317_one e272_to_h69_last e290_to_e549_weight e305_to_e311_small e30_to_e40_chk e38_to_e579_speed
 e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e499_to_e512_hit e645_to_x17_dig e92_to_e509_factor h20_to_h30_restart h32_to_x21_row.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e415_join.
Import Znumtheory Zpow_facts lin3e27_geo lin3e39_inst lin3e41_tow lin3e20_zone lin3e9_inv lin3e302_pure lin3e305_room lin3e262_exact lin3e261_last
 lin3e41_fin lin3e267_class lin3e267_law lin3e40_w4 lin3e42_fast lin3e92_crossz lin3e38_lvk lin3e15_ucls lin3e40_x lin3e38_sz lin3e415_floor
 lin3e302_positive.
Local Open Scope Z_scope.
Local Opaque factor kapLv lin3e259_origin.income.
Lemma fifth_low P : RegSz P -> Z.of_N (RloG ucf3A (Pnx P))<=4^Z.of_nat P.
Proof.
 intros (B & _). pose proof (p4_lin P ltac:(lia)).
 unfold RloG,Pnx. change (ub ucf3A) with 3%N. lia.
Qed.
End lin3e415_join.

Module lin3h42_four.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e35_kap lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e40_l3 lin3e39_inst lin3e20_zone lin3e514_deficit
 lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e41_fin lin3e252_link lin3e302_pure lin3e38_lvl
 lin3e42_fast lin3e15_ucls lin3e39_ncfz lin3h32_band lin3h32_line lin3e581_range lin3e267_class lin3e267_law lin3e270_range lin3h41_class lin3h41_mass
 lin3h41_ok lin3h42_nine lin3h32_rows lin3h36_four lin3e549_weight lin3h41_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
Lemma lo4_floor ka : (3<=ka)%nat -> lin3e40_w4.lo4K ka<=4^Z.of_nat (upstairs ka).
Proof.
 intro K. destruct (regA_PL ka 2 K) as ((B & _) & _).
 unfold lin3e40_w4.lo4K. change (PL ka 3) with (Pnx (PL ka 2)). change (upstairs ka) with (PL ka 2).
 pose proof (lin3e38_lvk.p4_lin (PL ka 2) ltac:(lia)).
 unfold RloG,Pnx. change (ub ucb3) with 3%N. lia.
Qed.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Theorem three_from_two ka w U2 K2 u rs G U3 K3 U' :
 (9<=ka)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 lin3ex6_open.openReady ka ->
 lin3x17_row.rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 ->
 ladderG (e2 ka) (W2 ka) u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+4*U3+8<=U2)%nat -> (length rs+2*U3+4<=K2)%nat ->
 rich (upstairs ka) G -> readyGap (e2 ka) (rs,G,None,None) ->
 (K3<=U3)%nat -> (length rs+2<=u)%nat -> cfL (lamT 2) U3 K3*coefAt u (length rs-1)<=wt U' ->
 lin3x17_row.rowRect (e4 ka w) (W4 ka (coefAt u (length rs-1))) (xinR (e2 ka) (fun u=>am ka u) u rs G) U3 K3.
Proof.
 intros K HU HU9 Lf R2 L Hn HU2 HK2 Ri G0 HK Dp Top. assert (K3':(3<=ka)%nat) by lia.
 apply (lin3h42_nine.three_rect ka w _ _ U3 K3 U' K HU HU9 Lf (coef_pos _ _) (lin3x34_cap.deep_unit u (length rs-1) ltac:(lia) ltac:(lia)) HK Top).
 - intros m Hm.
   pose proof (lin3h42_mass.massQ (e2 ka) (W2 ka) _ U2 K2 R2 m u rs G L Hn ltac:(lia) ltac:(lia) Ri G0) as M.
   unfold upMass in M. cbn [dlam dkap dP d3K] in M.
   rewrite (lin3e41_fin.kapT_S ka 1),(lin3e41_fin.lamT_S 1).
   rewrite M. rewrite <-lam3_T. change (PL ka 2) with (upstairs ka).
   rewrite (cf_coef u (length rs-1) ltac:(lia)). unfold W2.
   generalize (lamNext lam3^Z.of_nat m),(factor (upstairs ka) lam3),(cfL lam3 u (length rs-1)),(factor (upperP ka) lam2),(wt 0),(seed ka).
   intros. ring.
 - apply (Z.le_trans _ _ _ (lo4_floor ka K3')).
   apply (lin3h42_nine.born_floor (e2 ka) (W2 ka) _ U2 K2 u rs G R2);[|cbn [dlo d3K];unfold lo3K,RloG;lia|exact L|exact Hn|lia|lia|exact Ri|exact G0].
   cbn [dkap d3K]. exact (lin3e305_room.kap_all ka 1 K3').
Qed.
Theorem upper_rect ka w a b w' c0 cf x5 U' U5 K5 B :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in
 let W5:=factor P (lamT 2)*(cf*W4 ka c0) in
 (9<=ka)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat -> 0<=c0 -> lin3ex6_wave.carried ka 2 W5 -> 1<=cf -> 1<=B -> (K5<=U5)%nat ->
 2^40*lamT 2^8*(B*(cfL (lamT 3) U5 K5*(cf*c0)))<=wt U' ->
 (forall m, (m<=U5)%nat -> massG e5 W5 (dlam e5^Z.of_nat m) (x5 m)) -> 4^Z.of_nat P<=x5 0%nat ->
 lin3x17_row.rowRect e5 W5 x5 U5 K5 /\
 (forall u1 k1 v, (k1<=u1)%nat -> (u1<=U5)%nat -> (k1<=K5)%nat -> massG e5 W5 (cfL (dlam e5) u1 k1) v ->
   1024*B*vL (dlam e5) (dkap e5) v<=(dlam e5-1)*(4^Z.of_nat P)^4).
Proof.
 intros e e5 P W5 K HU HU9 C0 D0 CF B1 HK5 Top Hin5 Lo0.
 assert (K3:(3<=ka)%nat) by lia. assert (K6:(6<=ka)%nat) by (clear - K;lia).
 set (W:=W4 ka c0) in *.
 assert (HW:0<=W).
 { unfold W,W4. pose proof (lin3h36_four.unit_sign ka K) as Sg. revert Sg.
   generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s Sg.
   replace (f1*(f2*(c0*s))) with (c0*(f1*(f2*s))) by ring. apply Z.mul_nonneg_nonneg;lia. }
 pose proof (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' K3) as (EP & EL & EK & ER). fold e e5 in EP,EL,EK,ER.
 assert (El4:dlam e=lamT 2) by reflexivity.
 assert (El5:dlam e5=lamT 3) by reflexivity.
 pose proof (lam_low 2) as L2. pose proof (lam_low 3) as L3.
 pose proof (lin3e305_room.kap_all ka 3 K3) as Y3.
 pose proof (regA_PL ka 3 K3) as R. change (PL ka 3) with P in R.
 pose proof (lin3e302_positive.factor_pos P (lamT 2) ltac:(clear - L2;lia)) as FP.
 assert (W50:0<=W5) by (unfold W5;apply Z.mul_nonneg_nonneg;[(clear - D0 FP P; lia)|apply Z.mul_nonneg_nonneg;(first [clear - CF D0 HW W; lia | clear - CF D0; lia | clear - D0 HW W; lia | lia])]).
 set (v0:=x5 0%nat) in *.
 assert (M0:vL (dlam e5) (dkap e5) v0=factor P (lamT 2)*(cf*W)).
 { pose proof (Hin5 0%nat ltac:(clear;lia)) as M0. fold v0 in M0. unfold massG in M0.
   change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. exact M0. }
 destruct (lin3ex6_next.widths_wide ka 2 K6 ltac:(clear - K6;lia)) as (W1 & W2).
 assert (Wd:(2*S (ka+11)<=PbK ka)%nat) by (unfold childH,lin3e270_range.span in W1;(clear - W1;lia)).
 assert (OK:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U5)%nat -> (k1<=K5)%nat -> massG e5 W5 (cfL (dlam e5) u1 k1) v ->
   dlo e5<=v<=dM e5 /\ 1024*B*vL (dlam e5) (dkap e5) v<=(dlam e5-1)*(4^Z.of_nat P)^4).
 { intros u1 k1 v Hk Hu Hkk M.
   pose proof (cf_pos (dlam e5) u1 k1 ltac:(rewrite El5;exact L3)) as C5.
   assert (C5t:cfL (dlam e5) u1 k1<=cfL (lamT 3) U5 K5).
   { rewrite El5. exact (cf_rect (lamT 3) u1 k1 U5 K5 L3 Hk Hu Hkk HK5). }
   set (c5:=cfL (dlam e5) u1 k1) in *.
   assert (V00:0<=cf*W) by (apply Z.mul_nonneg_nonneg;(clear - CF HW W;lia)).
   apply (lin3ex6_next.next_bound e e5 (c5*(cf*W)) (cf*W) v v0 B EP EL EK eq_refl).
   - exact (lin3e415_join.fifth_low P (proj1 R)).
   - exact R.
   - rewrite El4. clear - L2;lia.
   - exact Y3.
   - exact B1.
   - unfold massG in M. rewrite M. unfold W5. apply alg6.
   - exact M0.
   - split;[exact V00|]. (clear - C5 CF D0 ER FP HW L2 P W c5 e5; nia).
   - exact Lo0.
   - rewrite El4. unfold W,W4.
     replace (c5*(cf*(factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c0*seed ka)))))
       with ((c5*(cf*c0))*(factor (upstairs ka) lam3*(factor (upperP ka) lam2*seed ka)))
       by (generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka);intros;ring).
     assert (CC:0<=cf*c0) by (apply Z.mul_nonneg_nonneg;(clear - C0 CF;lia)).
     assert (CC5:0<=c5*(cf*c0)) by (apply Z.mul_nonneg_nonneg;(clear - C5 CC c5;lia)).
     assert (B0:0<=B) by (clear - B1;lia).
     apply (lin3h43_window.four_smallL ka U' (c5*(cf*c0)) B K HU HU9 CC5 B0).
     apply (Z.le_trans _ (2^40*lamT 2^8*(B*(cfL (lamT 3) U5 K5*(cf*c0)))));[|exact Top].
     apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[(clear;lia)|apply Z.pow_nonneg;(clear - L2;lia)]|].
     apply Z.mul_le_mono_nonneg_l;[(clear - B1;lia)|]. apply Z.mul_le_mono_nonneg_r;[exact CC|exact C5t]. }
 split;[|intros u1 k1 v Hk Hu Hkk M;exact (proj2 (OK u1 k1 v Hk Hu Hkk M))].
 exact (lin3ex6_rect.carried_rect ka 2 lin3e40_x.ucf3A (ka+11) a b w' W5 x5 U5 K5 K6 ltac:(clear - K6;lia) (or_introl (conj eq_refl eq_refl)) D0
  (lin3e267_class.fifth_ok ka a b w' K3) W50 Hin5 ltac:(intros u1 k1 v Hk Hu Hkk M;exact (proj1 (OK u1 k1 v ltac:(clear - Hk;lia) Hu Hkk M)))).
Qed.
End lin3h42_four.

Module lin3h63_point.
Import Znumtheory Zpow_facts lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e27_geo lin3h17_e546_gate lin3e525_tick lin3h22_values
 lin3e302_pure lin3e38_lvl lin3e15_ucls lin3e39_ncfz lin3h32_line lin3e581_range lin3e267_class lin3e270_range lin3h41_mass lin3h41_four lin3h42_nine
 lin3h51_adm.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Theorem next_point ka i cl h kc jc kk a b w W x U K u rs G U1 K1 B :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l u (length rs-1)*W) in
 (6<=ka)%nat -> (2<=i<=199+ka)%nat -> rowRect e W x U K ->
 1024*B*(cfL l u (length rs-1)*W)<=(l-1)*(4^Z.of_nat (lin3e38_lvl.PL ka (S i)))^4 ->
 (K1<=U1)%nat -> 8192*l^8*(1*cfL (dlam e1) U1 K1)<=B ->
 lin3ex6_wave.carried ka (S i) W1 ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+4*U1+8<=U)%nat -> (length rs+2*U1+4<=K)%nat -> rich P G ->
 readyGap e (rs,G,None,None) ->
 rowRect e1 W1 (xinR e x u rs G) U1 K1 /\
 (forall u1 k1 v B1, (k1<=u1)%nat -> (u1<=U1)%nat -> (k1<=K1)%nat -> 1<=B1 ->
    8192*l^8*(B1*cfL (dlam e1) u1 k1)<=B -> massG e1 W1 (cfL (dlam e1) u1 k1) v ->
    1024*B1*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4).
Proof.
 intros e e1 P l W1 Hka I RG S1 HK1 HB DW L Hn HU HK Ri G0.
 assert (K3:(3<=ka)%nat) by lia.
 pose proof RG as (HD & HA & H4 & Hl & HW & Hin & Htest & _).
 destruct (lin3ex6_next.widths_wide ka (S i) Hka ltac:(lia)) as (Wa & Wb). unfold childH in Wa,Wb.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:((clear - Wa; lia)))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 set (x1:=xinR e x u rs G) in *.
 assert (Hin1:forall m, (m<=U1)%nat -> massG e1 W1 (dlam e1^Z.of_nat m) (x1 m)).
 { intros m Hm. exact (lin3h42_mass.input_lawQ e W x U K RG e1 u rs G m EL EK L Hn ltac:((clear - ER HU Hl Hm e e1 l; lia)) ltac:((clear - HK Hl Hm e e1 l; lia)) Ri G0). }
 assert (Lo0:4^Z.of_nat P<=x1 0%nat).
 { assert (Y2:0<=dkap e) by exact (lin3e305_room.kap_all ka (S i) K3).
   assert (Lo1:1<=dlo e) by (change (1<=Z.of_N (RloG cl (lin3e38_lvl.PL ka (S (S i)))));unfold RloG;(clear - Hl e e1 l; lia)).
   exact (lin3h42_nine.born_floor e W x U K u rs G RG Y2 Lo1 L Hn ltac:((clear - ER HK1 HU Hl e e1 l; lia)) ltac:((clear - HK Hl e e1 l; lia)) Ri G0). }
 set (V0:=cfL l u (length rs-1)*W) in *.
 assert (V00:0<=V0).
 { apply Z.mul_nonneg_nonneg;[|exact HW]. pose proof (cf_pos l u (length rs-1) Hl). (clear - H l; lia). }
 assert (M0:vL (dlam e1) (dkap e1) (x1 0%nat)=factor P l*V0).
 { pose proof (Hin1 0%nat ltac:((clear; lia))) as M0. unfold massG in M0.
   change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. exact M0. }
 assert (L1:4<=dlam e1) by (change (4<=lamT (S (S i)));pose proof (lam_low (S (S i)));(clear - H;lia)).
 assert (L2:2<=l) by (clear - Hl e e1 l; lia).
 assert (W10:0<=W1).
 { unfold W1. apply Z.mul_nonneg_nonneg;[|exact V00].
   pose proof (lin3e302_positive.factor_pos P l ltac:((clear - L2 l; lia))). clear - H P l;lia. }
 assert (OK:forall u1 k1 v B1, (k1<=u1)%nat -> 1<=B1 -> 8192*l^8*(B1*cfL (dlam e1) u1 k1)<=B ->
   massG e1 W1 (cfL (dlam e1) u1 k1) v ->
   dlo e1<=v<=dM e1 /\ 1024*B1*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4).
 { intros u1 k1 v B1 Hk B1p HB1 M.
   pose proof (cf_pos (dlam e1) u1 k1 L1) as C5.
   set (c5:=cfL (dlam e1) u1 k1) in *.
   apply (lin3ex6_next.tower_bound ka i cl h kc jc kk a b w (c5*V0) V0 v (x1 0%nat) (8192*l^8*B1) B1 Hka I B1p).
   - split;[exact V00|]. clear - C5 V00. nia.
   - fold e l. apply (Z.le_trans _ (1024*B*V0));[|exact S1].
     revert HB1. replace (8192*l^8*(B1*c5)) with (8192*l^8*B1*c5) by ring. generalize (8192*l^8*B1).
     clear - V00. intros t HB.
     assert (A2:t*c5*V0<=B*V0) by (apply Z.mul_le_mono_nonneg_r;lia).
     lia.
   - apply Z.le_refl.
   - unfold massG in M. change (vL (dlam e1) (dkap e1) v=factor P l*(c5*V0)). rewrite M. unfold W1. ring.
   - exact M0.
   - exact Lo0. }
 split;[|intros u1 k1 v B1 Hk Hu Hkk B1p HB1 M;exact (proj2 (OK u1 k1 v B1 Hk B1p HB1 M))].
 assert (OKr:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U1)%nat -> (k1<=K1)%nat -> massG e1 W1 (cfL (dlam e1) u1 k1) v -> dlo e1<=v<=dM e1).
 { intros u1 k1 v Hk Hu Hkk M.
   assert (Q:8192*l^8*(1*cfL (dlam e1) u1 k1)<=B).
   { apply (Z.le_trans _ (8192*l^8*(1*cfL (dlam e1) U1 K1)));[|exact HB].
     pose proof (cf_rect (dlam e1) u1 k1 U1 K1 L1 Hk Hu Hkk HK1) as C5t.
     assert (T0:0<=8192*l^8) by (apply Z.mul_nonneg_nonneg;[(clear; lia)|apply Z.pow_nonneg;(clear - L2 l; lia)]).
     apply Z.mul_le_mono_nonneg_l;[exact T0|]. (clear - C5t e1; lia). }
   exact (proj1 (OK u1 k1 v 1 Hk (Z.le_refl 1) Q M)). }
 exact (lin3ex6_rect.carried_rect ka (S i) ucb3 (span ka (S i)) a b w W1 x1 U1 K1 Hka ltac:((clear - I; lia)) (or_intror (conj (le_n_S _ _ (proj1 I)) eq_refl)) DW
  (lin3ex6_next.tower_wide ka (S i) a b w Hka ltac:((clear - I; lia))) W10 Hin1 ltac:(intros u1 k1 v Hk Hu Hkk M;exact (OKr u1 k1 v ltac:(clear - Hk;lia) Hu Hkk M))).
Qed.
Import lin3h36_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Theorem four_point ka w a b w' c0 x U3 K3 u rs G U' U5 K5 :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) u (length rs-1)*W) in
 (9<=ka)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 rowRect e W x U3 K3 -> 0<=c0 -> (lin3x34_cap.deepUnit c0) ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3 /\ length rs+2<=u)%nat -> (u+4*U5+8<=U3)%nat -> (length rs+2*U5+4<=K3)%nat ->
 rich P G -> readyGap e (rs,G,None,None) -> (K5<=U5)%nat ->
 2^40*lamT 2^8*(1*(cfL (lamT 3) U5 K5*(cfL (lamT 2) u (length rs-1)*c0)))<=wt U' ->
 rowRect e5 W5 (xinR e x u rs G) U5 K5 /\
 (forall u1 k1 v B, (k1<=u1)%nat -> (u1<=U5)%nat -> (k1<=K5)%nat -> 1<=B ->
    2^40*lamT 2^8*(B*(cfL (lamT 3) u1 k1*(cfL (lamT 2) u (length rs-1)*c0)))<=wt U' ->
    massG e5 W5 (cfL (dlam e5) u1 k1) v ->
    1024*B*vL (dlam e5) (dkap e5) v<=(dlam e5-1)*(4^Z.of_nat P)^4).
Proof.
 intros e e5 P W W5 K HU HU9 RG C0 D0 L Hn HU3 HK3 Ri G0 HK5 Top. destruct Hn as (Hn1 & Hn2 & Dn). pose proof (conj Hn1 Hn2) as Hn.
 assert (K3':(3<=ka)%nat) by lia.
 pose proof (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' K3') as (EP & EL & EK & ER). fold e e5 in EP,EL,EK,ER.
 pose proof (lam_low 2) as L2.
 assert (Hin:forall m, (m<=U5)%nat -> massG e5 W5 (dlam e5^Z.of_nat m) (xinR e x u rs G m)).
 { intros m Hm. exact (lin3h42_mass.input_lawQ e W x U3 K3 RG e5 u rs G m EL EK L Hn ltac:(clear - ER HU3 Hm L2 e5;lia) ltac:(clear - ER HK3 Hm L2 e5;lia) Ri G0). }
 assert (Lo:4^Z.of_nat P<=xinR e x u rs G 0%nat).
 { exact (lin3h42_nine.born_floor e W x U3 K3 u rs G RG (lin3e305_room.kap_all ka 2 K3') ltac:(change (dlo e) with (lin3e40_w4.lo4K ka);unfold lin3e40_w4.lo4K,RloG;(clear - L2 e5;lia))
      L Hn ltac:(clear - HK5 HU3 L2 e5;lia) ltac:(clear - ER HK3 HK5 L2 e5;lia) Ri G0). }
 split.
 - exact (proj1 (lin3h42_four.upper_rect ka w a b w' c0 (cfL (lamT 2) u (length rs-1)) _ U' U5 K5 1 K HU HU9 C0 (lin3ex6_wave.carried_four ka c0 u (length rs-1) ltac:(clear - K;lia) D0 ltac:(clear - Dn Hn1 Hn2 L2 e5;lia) ltac:(clear - Dn Hn1 L2 e5;lia)) (cf_pos _ _ _ L2) (Z.le_refl 1) HK5 Top Hin Lo)).
 - intros u1 k1 v B Hk Hu Hkk B1 TopB M.
   exact (proj2 (lin3h42_four.upper_rect ka w a b w' c0 (cfL (lamT 2) u (length rs-1)) _ U' u1 k1 B K HU HU9 C0 (lin3ex6_wave.carried_four ka c0 u (length rs-1) ltac:(clear - K;lia) D0 ltac:(clear - Dn Hn1 Hn2 L2 e5;lia) ltac:(clear - Dn Hn1 L2 e5;lia)) (cf_pos _ _ _ L2) B1 Hk TopB
     (fun m Hm => Hin m ltac:(clear - Hm Hu L2 e5;lia)) Lo) u1 k1 v Hk (Nat.le_refl _) (Nat.le_refl _) M).
Qed.
End lin3h63_point.
