From L3 Require lin3e272_lift lin3e302_positive lin3e305_room lin3e38_lvk lin3e40_w4 lin3e40_x lin3e415_join.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e42_fast lin3h30_ladder lin3e40_l3 lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e549_weight lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e252_link lin3e302_pure lin3e38_lvl lin3e42_fast lin3e15_ucls lin3e39_ncfz lin3h32_band lin3h32_line.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e267_law lin3e270_range lin3h41_class lin3h41_mass lin3h41_ok lin3h42_rect lin3h42_mass lin3h42_nine lin3h32_rows lin3h36_four lin3e549_weight lin3h41_four lin3h43_window.
Local Open Scope Z_scope.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Lemma next_high l : 16<=l -> lamNext l<=l^5 /\ 16<=lamNext l.
Proof.
 intro L. unfold lamNext,muL.
 assert (A:16<=l*(4*l-3)<=4*l^2) by nia.
 assert (B:(l*(4*l-3))^2<=(4*l^2)^2) by (apply Z.pow_le_mono_l;lia).
 replace ((4*l^2)^2) with (16*l^4) in B by ring.
 assert (C:l^5=l*l^4) by ring. assert (D:0<=l^4) by (apply Z.pow_nonneg;lia).
 split;[nia|]. rewrite Z.pow_2_r. nia.
Qed.
Lemma lam4_sixteen : 16<=lamT 2.
Proof. rewrite lin3e252_link.lam4_eq. exact (proj2 (next_high lam3 lam3_sixteen)). Qed.
Lemma lo4_floor ka : (3<=ka)%nat -> lin3e40_w4.lo4K ka<=4^Z.of_nat (upstairs ka).
Proof.
 intro K. destruct (regA_PL ka 2 K) as ((B & _) & _).
 unfold lin3e40_w4.lo4K. change (PL ka 3) with (Pnx (PL ka 2)). change (upstairs ka) with (PL ka 2).
 pose proof (lin3e38_lvk.p4_lin (PL ka 2) ltac:(lia)).
 unfold RloG,Pnx. change (ub ucb3) with 3%N. lia.
Qed.
Theorem three_from_two ka w U2 K2 u rs G U3 K3 U' :
 (9<=ka<=17)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 lin3e272_lift.frozenLifts (lin3e272_lift.contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 ->
 ladderG (e2 ka) (W2 ka) u 0 rs -> (1<=length rs<=S u)%nat -> (u+4*U3+8<=U2)%nat -> (length rs+2*U3+4<=K2)%nat ->
 rich (upstairs ka) G -> readyGap (e2 ka) (rs,G,None,None) ->
 (K3<=U3)%nat -> cfL (lamT 2) U3 K3*coefAt u (length rs-1)<=wt U' ->
 rowRect (e4 ka w) (W4 ka (coefAt u (length rs-1))) (xinR (e2 ka) (fun u=>am ka u) u rs G) U3 K3.
Proof.
 intros K HU HU9 Lf R2 L Hn HU2 HK2 Ri G0 HK Top. assert (K3':(3<=ka)%nat) by lia.
 apply (three_rect ka w _ _ U3 K3 U' K HU HU9 Lf (coef_pos _ _) (coef_div _ _) HK Top).
 - intros m Hm.
   pose proof (massQ (e2 ka) (W2 ka) _ U2 K2 R2 m u rs G L Hn ltac:(lia) ltac:(lia) Ri G0) as M.
   unfold upMass in M. cbn [dlam dkap dP d3K] in M.
   rewrite (lin3e41_fin.kapT_S ka 1),(lin3e41_fin.lamT_S 1).
   rewrite M. rewrite <-lam3_T. change (PL ka 2) with (upstairs ka).
   rewrite (cf_coef u (length rs-1) ltac:(lia)). unfold W2.
   generalize (lamNext lam3^Z.of_nat m),(factor (upstairs ka) lam3),(cfL lam3 u (length rs-1)),(factor (upperP ka) lam2),(wt 0),(seed ka).
   intros. ring.
 - apply (Z.le_trans _ _ _ (lo4_floor ka K3')).
   apply (born_floor (e2 ka) (W2 ka) _ U2 K2 u rs G R2);[|cbn [dlo d3K];unfold lo3K,RloG;lia|exact L|exact Hn|lia|lia|exact Ri|exact G0].
   cbn [dkap d3K]. exact (lin3e305_room.kap_all ka 1 K3').
Qed.
Theorem upper_rect ka w a b w' c0 cf x5 U' U5 K5 B :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in
 let W5:=factor P (lamT 2)*(cf*W4 ka c0) in
 (9<=ka<=17)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat -> 0<=c0 -> (lam2^2 | c0) -> 1<=cf -> 1<=B -> (K5<=U5)%nat ->
 2^40*lamT 2^8*(B*(cfL (lamT 3) U5 K5*(cf*c0)))<=wt U' ->
 (forall m, (m<=U5)%nat -> massG e5 W5 (dlam e5^Z.of_nat m) (x5 m)) -> 4^Z.of_nat P<=x5 0%nat ->
 rowRect e5 W5 x5 U5 K5 /\
 (forall u1 k1 v, (k1<=u1)%nat -> (u1<=U5)%nat -> (k1<=K5)%nat -> massG e5 W5 (cfL (dlam e5) u1 k1) v ->
   1024*B*vL (dlam e5) (dkap e5) v<=(dlam e5-1)*(4^Z.of_nat P)^4).
Proof.
 intros e e5 P W5 K HU HU9 C0 D0 CF B1 HK5 Top Hin5 Lo0.
 assert (K3:(3<=ka)%nat) by lia. assert (K6:(6<=ka)%nat) by lia.
 set (W:=W4 ka c0) in *.
 assert (HW:0<=W).
 { unfold W,W4. pose proof (unit_sign ka K) as Sg. revert Sg.
   generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s Sg.
   replace (f1*(f2*(c0*s))) with (c0*(f1*(f2*s))) by ring. apply Z.mul_nonneg_nonneg;lia. }
 pose proof (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' K3) as (EP & EL & EK & ER). fold e e5 in EP,EL,EK,ER.
 assert (El4:dlam e=lamT 2) by reflexivity.
 assert (El5:dlam e5=lamT 3) by reflexivity.
 pose proof (lam_low 2) as L2. pose proof (lam_low 3) as L3.
 pose proof (lin3e305_room.kap_all ka 3 K3) as Y3.
 pose proof (regA_PL ka 3 K3) as R. change (PL ka 3) with P in R.
 pose proof (lin3e302_positive.factor_pos P (lamT 2) ltac:(lia)) as FP.
 assert (W50:0<=W5) by (unfold W5;apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]).
 set (v0:=x5 0%nat) in *.
 assert (M0:vL (dlam e5) (dkap e5) v0=factor P (lamT 2)*(cf*W)).
 { pose proof (Hin5 0%nat ltac:(lia)) as M0. fold v0 in M0. unfold massG in M0.
   change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. exact M0. }
 destruct (upper_widths ka 2 K6 ltac:(lia)) as (W1 & W2).
 assert (Wd:(2*S (ka+11)<=PbK ka)%nat) by (unfold childH,lin3e270_range.span in W1;lia).
 assert (OK:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U5)%nat -> (k1<=K5)%nat -> massG e5 W5 (cfL (dlam e5) u1 k1) v ->
   okG e5 v /\ 1024*B*vL (dlam e5) (dkap e5) v<=(dlam e5-1)*(4^Z.of_nat P)^4).
 { intros u1 k1 v Hk Hu Hkk M.
   pose proof (cf_pos (dlam e5) u1 k1 ltac:(rewrite El5;exact L3)) as C5.
   assert (C5t:cfL (dlam e5) u1 k1<=cfL (lamT 3) U5 K5).
   { rewrite El5. exact (cf_rect (lamT 3) u1 k1 U5 K5 L3 Hk Hu Hkk HK5). }
   set (c5:=cfL (dlam e5) u1 k1) in *.
   assert (V00:0<=cf*W) by (apply Z.mul_nonneg_nonneg;lia).
   apply (next_ok e e5 (c5*(cf*W)) (cf*W) v v0 B (lin3e267_class.fifth_ok ka a b w' K3) eq_refl eq_refl EP EL EK eq_refl).
   - exact (lin3e415_join.fifth_low P (proj1 R)).
   - exact R.
   - rewrite El4. lia.
   - exact Y3.
   - exact B1.
   - unfold massG in M. rewrite M. unfold W5. apply alg6.
   - exact M0.
   - split;[exact V00|]. nia.
   - exact Lo0.
   - rewrite El4. unfold W,W4.
     replace (c5*(cf*(factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c0*seed ka)))))
       with ((c5*(cf*c0))*(factor (upstairs ka) lam3*(factor (upperP ka) lam2*seed ka)))
       by (generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka);intros;ring).
     assert (CC:0<=cf*c0) by (apply Z.mul_nonneg_nonneg;lia).
     assert (CC5:0<=c5*(cf*c0)) by (apply Z.mul_nonneg_nonneg;lia).
     assert (B0:0<=B) by lia.
     apply (four_smallL ka U' (c5*(cf*c0)) B K HU HU9 CC5 B0).
     apply (Z.le_trans _ (2^40*lamT 2^8*(B*(cfL (lamT 3) U5 K5*(cf*c0)))));[|exact Top].
     apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|].
     apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;[exact CC|exact C5t].
   - exact (upper_class ka 2 lin3e40_x.ucf3A (ka+11) a b w' (ka+11) W5 c5 v K3 Wd
       (unit_div ka (ka+11) _ cf c0 K6 ltac:(lia) D0) M). }
 split;[|intros u1 k1 v Hk Hu Hkk M;exact (proj2 (OK u1 k1 v Hk Hu Hkk M))].
 apply (rect_of e5 W5 x5 0%nat U5 K5);[|exact Hin5|intros u1 k1 v Hk Hu Hkk M;exact (proj1 (OK u1 k1 v Hk Hu Hkk M))].
 apply (aligned_row ka 2 lin3e40_x.ucf3A (ka+11) a b w' W5 x5 0%nat K6 ltac:(lia)).
 - apply (unit_div ka _ _ cf c0 K6);[unfold childH,lin3e270_range.span;lia|exact D0].
 - exact (lin3e267_class.fifth_ok ka a b w' K3).
 - exact (regA_PL ka 4 K3).
 - change (4<=dP e5)%nat. rewrite EP. unfold Pnx. lia.
 - change (4<=dlam e5). rewrite El5. exact L3.
 - exact W50.
 - intros u0 Hu0. apply Hin5. lia.
 - intros u1 k1 v Hk Hu M. exact (proj1 (OK u1 k1 v Hk ltac:(lia) ltac:(lia) M)).
Qed.
