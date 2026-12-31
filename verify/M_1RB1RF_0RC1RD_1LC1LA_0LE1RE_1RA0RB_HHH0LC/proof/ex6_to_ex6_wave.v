(* The same coefficient follows the mass from the first row to the last. *)
From Coq Require Import Arith Lia NArith ZArith Znumtheory Zpow_facts.
From L3 Require Import e227_to_e373_lift c7_to_e531_head e221_to_e308_gate e237_to_xx0_contact e270_land_to_land e270_to_e615_leaf e35_to_e702_origin
 e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow e481_to_e597_fixed e495_to_e498_short e508_to_e510_size e516_to_e581_gate ex6_to_ex6_row
 h17_to_x17_mark.
Unset Lia Cache. Unset Nia Cache.

Module lin3ex6_wave.
Import Zpow_facts lin3e35_kap lin3e35_hcr lin3e93_sweep lin3e41_tow lin3e9_inv lin3e27_geo lin3e302_slope lin3e581_range lin3e267_law Znumtheory
 lin3e38_lvl lin3e39_inst lin3e267_class lin3e269_middle lin3e508_dist lin3e579_speed lin3ex6_clear lin3ex6_row.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation okG := lin3h32_line.okG.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation tier := lin3e41_tow.mkLd.
Local Notation residue := lin3e267_law.residue.
Local Notation factor := lin3e302_pure.factor.
Local Notation spread := lin3e302_slope.spread.
Local Opaque kapT lamT.
Fixpoint zz (i:nat) : nat := match i with O => 18 | S n => 4*zz n+2 end.
Local Notation vv i := (speed i).
Lemma lam_low i : 4<=lamT i.
Proof. destruct (lam_four i) as [q E]. pose proof (lin3e40_w4.lamT_ge i). lia. Qed.
Lemma mu_low i : 13<=muL (lamT i). Proof. pose proof (lam_low i). unfold muL. lia. Qed.
Lemma lam_high i : lamT i<=p4 (zz i).
Proof.
 induction i as [|i IH];[vm_compute;discriminate|]. change (lamT (S i)) with (lamNext (lamT i)). cbn [zz]. pose proof (lam_low i) as L.
 rewrite Nat.add_comm,lin3e93_sweep.p4plus. change (p4 2) with 16. replace (4*zz i)%nat with (zz i+zz i+(zz i+zz i))%nat by lia.
 rewrite !lin3e93_sweep.p4plus.
 set (l:=lamT i) in *. set (q:=p4 (zz i)) in *. unfold lamNext,muL. rewrite Z.pow_2_r.
 assert (A:0<=l*(4*l-3)<=4*(q*q)) by nia. transitivity ((4*(q*q))*(4*(q*q)));[apply Z.mul_le_mono_nonneg;lia|]. replace (4*(q*q)*(4*(q*q))) with (16*(q*q*(q*q))) by ring. lia.
Qed.
Lemma vv_low i : (8<=vv i)%nat.
Proof. unfold speed. pose proof (Nat.pow_nonzero 2 i ltac:(lia)). lia. Qed.
Lemma vv_zz i : (vv i<=zz i)%nat.
Proof. induction i as [|i IH];[vm_compute;lia|]. unfold speed in *. cbn [zz]. rewrite Nat.pow_succ_r by lia. lia. Qed.
Lemma quad_pow a n : p4 a^Z.of_nat n=p4 (a*n).
Proof. rewrite !p4_eq,<-Z.pow_mul_r by lia. f_equal. lia. Qed.
Lemma cf_size i u k e : (e=u-k)%nat -> (k<=2*e+2)%nat -> 1<=cfL (lamT i) u k<=p4 ((zz i+1)*(3*e+2)) /\ (p4 (vv i*e) | cfL (lamT i) u k).
Proof.
 intros E K. pose proof (lam_low i) as L. pose proof (mu_low i) as Mu. pose proof (lam_high i) as U.
 unfold lin3h32_line.cfL. rewrite <-E.
 assert (A:1<=muL (lamT i)^Z.of_nat k<=p4 ((zz i+1)*k)).
 { split;[pose proof (Z.pow_pos_nonneg (muL (lamT i)) (Z.of_nat k) ltac:(lia) ltac:(lia));lia|]. rewrite <-quad_pow. apply Z.pow_le_mono_l. split;[lia|].
   rewrite Nat.add_1_r,lin3e93_sweep.fourS. unfold muL. lia. }
 assert (B:1<=lamT i^Z.of_nat e<=p4 (zz i*e)).
 { split;[pose proof (Z.pow_pos_nonneg (lamT i) (Z.of_nat e) ltac:(lia) ltac:(lia));lia|]. rewrite <-quad_pow. apply Z.pow_le_mono_l. lia. }
 split;[split|].
 - revert A B. generalize (muL (lamT i)^Z.of_nat k),(lamT i^Z.of_nat e). clear. intros. nia.
 - apply (Z.le_trans _ (p4 ((zz i+1)*k)*p4 (zz i*e))).
   + apply Z.mul_le_mono_nonneg;(clear - A B;lia).
   + rewrite <-lin3e93_sweep.p4plus. apply quad_le. clear - K. nia.
 - apply Z.divide_mul_r. destruct (scale_fours i) as [q Q]. rewrite <-p4_eq in Q. rewrite Q,Z.pow_mul_l,quad_pow. apply Z.divide_factor_r.
Qed.
Import lin3e302_positive.
(* Both adjusted factors reduce to -1 at the current width. *)
Definition gain0 (l:Z) := muL l^2*spread l.
Lemma factor_mod P l : exists z,factor P l=spread l*gain0 l+z*4^Z.of_nat P.
Proof.
 rewrite factor_product. destruct (pair_mod l (4^Z.of_nat P)) as [z E]. rewrite E.
 exists (spread l*muL l^2*z). unfold gain0. ring.
Qed.
Lemma gain_size i : 1<=gain0 (lamT i)<=p4 (5*zz i+5).
Proof.
 pose proof (lam_low i) as L. pose proof (lam_high i) as U.
 set (l:=lamT i) in *.
 assert (G:1<=gain0 l<=1024*l^5) by (unfold gain0,spread,muL;clear - L;nia).
 rewrite lin3e93_sweep.p4plus. change (p4 5) with 1024.
 replace (5*zz i)%nat with (zz i*5)%nat by lia. rewrite <-quad_pow. change (Z.of_nat 5) with 5.
 pose proof (Z.pow_le_mono_l l (p4 (zz i)) 5 ltac:(lia)). lia.
Qed.
Lemma waved_mul ka i h M B x : waved ka i h M B -> waved ka i h (x*M) (x*B).
Proof. intros [q Q]. exists (x*q). unfold wave in *. rewrite <-Z.mul_assoc,<-Q. ring. Qed.
Lemma waved_raise ka h P l M B : (S h<=P)%nat ->
 (mZ h | M+(l-1)*wave ka B) ->
 (mZ h | factor P l*M+(lamNext l-1)*wave ka (gain0 l*B)).
Proof.
 intros H [q Q]. destruct (factor_mod P l) as [z Z0].
 assert (D:exists y,4^Z.of_nat P=y*mZ h)
   by (exists (p4 (P-S h));rewrite mZ_p4,<-p4_eq,(p4_split (S h) _ H);ring).
 destruct D as [y Y]. exists (spread l*gain0 l*q+z*y*M).
 rewrite Z0,Y,spread_split. unfold wave in *.
 transitivity (spread l*gain0 l*(q*mZ h)+z*y*M*mZ h);[|ring].
 rewrite <-Q. ring.
Qed.

Definition roomy (i t r:nat) (B:Z) : Prop :=
 (4*i+15<=t<=r)%nat /\ 1<=B /\ (p4 t | B) /\ 1048576*B<=p4 r /\ p4 (2*i+11)*Z.of_nat (r+8*(zz i+1))<=p4 t.
Definition carried (ka i:nat) (W:Z) : Prop := exists t r B,roomy i t r B /\ forall h,(2*S (h+2)<=P0K ka)%nat -> waved ka i h W B.
Lemma quad_above n : Z.of_nat n+1<=p4 n.
Proof. induction n as [|n IH];[vm_compute;discriminate|]. rewrite lin3e93_sweep.fourS. lia. Qed.
Lemma roomy_marker i t r B u k : roomy i t r B -> (3*k<=2*u+2)%nat -> (k<=u)%nat -> exists t' r',(t<=t')%nat /\ (t'<=r')%nat /\
 1<=cfL (lamT i) u k*B /\ (p4 t' | cfL (lamT i) u k*B) /\ 1048576*(cfL (lamT i) u k*B)<=p4 r' /\ p4 (2*i+11)*Z.of_nat r'<=p4 t'.
Proof.
 intros (Tr & B1 & Dv & Br & Rm) K KU. set (e:=(u-k)%nat). destruct (cf_size i u k e eq_refl ltac:(unfold e;lia)) as (C & Cd).
 pose proof (vv_zz i) as V1. pose proof (vv_low i) as V2.
 exists (t+vv i*e)%nat,(r+(zz i+1)*(3*e+2))%nat. set (cf:=cfL (lamT i) u k) in *.
 split;[lia|]. split;[(clear - Cd Dv K Tr V1 V2 cf e;nia)|]. split;[nia|]. split;[|split].
 - rewrite lin3e93_sweep.p4plus. destruct Cd as [q1 Q1]. destruct Dv as [q2 Q2]. exists (q1*q2). rewrite Q1,Q2. ring.
 - rewrite lin3e93_sweep.p4plus. replace (1048576*(cf*B)) with ((1048576*B)*cf) by ring.
   apply Z.mul_le_mono_nonneg;[(clear - B1;lia)|exact Br|(clear - C;lia)|exact (proj2 C)].
 - assert (Y:Z.of_nat e+1<=p4 (vv i*e)) by (pose proof (quad_above (vv i*e)) as Q;clear - Q V2;nia).
   rewrite (lin3e93_sweep.p4plus t). pose proof (lin3e93_sweep.four_pos (2*i+11)) as P0.
   apply (Z.le_trans _ (p4 (2*i+11)*Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+1))).
   + rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;lia.
   + apply Z.mul_le_mono_nonneg;(clear - Cd Dv P0 Rm Y cf e;lia).
Qed.
Lemma p0_room ka t r : (7<=t<=ka)%nat -> 1024*Z.of_nat r<=p4 t -> (t<=r)%nat -> (2*S (ka+r-1+2)<=P0K ka)%nat.
Proof.
 intros T R H. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (quad_le t ka ltac:(lia)) as Q. pose proof (lin3e510_spans.scale_bound ka ltac:(lia)) as S0. unfold P0K. lia.
Qed.
Lemma widths_all ka i : (3<=ka)%nat -> (i<=ka+4)%nat ->
 (2*S (childH ka i+2)<=P0K ka)%nat /\ (2*S (childH ka i)<=PbK ka)%nat /\ (childH ka i<=PL ka 1)%nat.
Proof.
 intros K I. pose proof (lin3e38_win.P2_ka ka ltac:(lia) : (4*ka+30<=PL ka 1)%nat). pose proof (LpN_lin (ka-1)).
 unfold childH,span,PbK,P0K,lK. lia.
Qed.
Lemma marker_cases ka i W u k : (3<=ka)%nat -> (i<=ka+4)%nat -> carried ka i W -> (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 exists h B,usable ka i h B /\ waved ka i h (cfL (lamT i) u k*W) B.
Proof.
 intros K I (t & r & B & Rm & Wv) Hk Hu. destruct (roomy_marker i t r B u k Rm Hk Hu) as (t' & r' & A1 & A2 & A4 & A5 & A6 & A7).
 destruct Rm as (Tr & _).
 set (cf:=cfL (lamT i) u k) in *.
 destruct (le_dec (ka+2*i+7) t') as [Far|Near].
 - set (h:=childH ka i). destruct (widths_all ka i ltac:(lia) ltac:(lia)) as (W0 & _ & _). fold h in W0.
   assert (Sh:S h=(ka+2*i+7)%nat) by (unfold h,childH,span;lia).
   assert (D0:(mZ h | cf*B)) by (rewrite mZ_p4;apply (Z.divide_trans _ (p4 t'));[rewrite (p4_split (S h) t' ltac:(lia));apply Z.divide_factor_l|exact A5]).
   exists h,0. split;[split;[unfold h in *;lia|left;auto]|].
   destruct (waved_mul ka i h W B cf (Wv h W0)) as [q Q]. destruct D0 as [q0 Q0].
   unfold wave in Q. rewrite Q0 in Q. exists (q-(lamT i-1)*(87+30*p4 ka)*q0).
   rewrite (Z.mul_sub_distr_r q),<-Q. unfold wave. ring.
 - set (t1:=Nat.min t' ka). exists (ka+r'-1)%nat,(cf*B).
   assert (T1:(t1<=ka)%nat) by (clear - A5 cf t1;lia). assert (T2:(2*i+7<=t1)%nat) by lia. assert (T3:(t1<=r')%nat) by lia.
   assert (T4:p4 t'<=p4 (2*i+6)*p4 t1) by (rewrite <-lin3e93_sweep.p4plus;apply quad_le;lia).
   assert (Q1:1024*Z.of_nat r'<=p4 t1).
   { apply (Z.mul_le_mono_pos_l _ _ _ (lin3e93_sweep.four_pos (2*i+6))).
     rewrite Z.mul_assoc. change 1024 with (p4 5). rewrite <-lin3e93_sweep.p4plus.
     eapply Z.le_trans;[|exact T4]. eapply Z.le_trans;[|exact A7].
     apply Z.mul_le_mono_nonneg_r;[lia|apply quad_le;lia]. }
   (* The digit reserve already dominates 10^i, since 10 <= 4^2. *)
   assert (Q2:8192*powZ 10 i<=p4 t1).
   { apply (Z.le_trans _ (p4 (7+2*i)));[|apply quad_le;lia].
     rewrite lin3e93_sweep.p4plus,<-quad_pow. change (p4 7) with 16384. change (p4 2) with 16.
     pose proof (ten_pos i). pose proof (Z.pow_le_mono_l 10 16 (Z.of_nat i) ltac:(lia)). unfold powZ in *. lia. }
   assert (Dv:(p4 t1 | cf*B)) by (apply (Z.divide_trans _ (p4 t'));[rewrite (p4_split t1 t' ltac:(lia));apply Z.divide_factor_l|exact A5]).
   pose proof (p0_room ka t1 r' ltac:(clear - A1 A5 Dv I Near T1 Tr cf t1;lia) Q1 T3) as W0. pose proof (waved_mul ka i _ W B cf (Wv _ W0)) as Wc.
   split;[|exact Wc].
   split;[unfold childH,span;lia|]. right. exists t1,r'. split;[reflexivity|]. split;[exact T1|].
   split;[lia|]. split;[exact A4|]. split;[exact Dv|]. split;[exact A6|]. split;[exact Q1|exact Q2].
Qed.
(* The bare opening mass has a window, before its size is known. *)
Theorem carried_window ka i W v : (3<=ka)%nat -> (i<=ka+4)%nat -> carried ka i W ->
 vL (lamT i) (kapT ka i) v=W -> exists h,windows ka i h (v mod mZ h).
Proof.
 intros K I C E. destruct (marker_cases ka i W 0 0 K I C ltac:(lia) ltac:(lia)) as (h & B & F & Wv).
 exists h. apply (own_windows ka i h B K F _ v Wv). rewrite E. exact (eq_sym (Z.mul_1_l W)).
Qed.
Import lin3e270_complete.
Lemma tower_descriptor ka i : (3<=ka)%nat -> (i<=ka+4)%nat ->
 let d:=tier ka i in
 LvD d /\ lin3e316_wide.wide d.
Proof.
 intros K I d. destruct (widths_all ka i K I) as (_ & U & V).
 unfold childH in U,V.
 pose proof (higher_windows ka i ltac:(lia) ltac:(lia)) as W.
 split.
 - exact (valid_window ka i (span ka i) (residue ka (span ka i) i) ltac:(lia) W).
 - split;[exact (regPL ka (S i) ltac:(lia))|].
   exact W.
Qed.
Section Profile.
Variables (ka i:nat) (W:Z).
Hypothesis K : (3<=ka)%nat.
Hypothesis I : (i<=ka+4)%nat.
Hypothesis Cr : carried ka i W.
Local Notation e := (tier ka i).
Theorem carried_ok u k v : (3*k<=2*u+2)%nat ->
 massG e W (cfL (dlam e) u k) v -> dlo e<=v<=dM e -> okG e v.
Proof.
 intros H M Bd.
 destruct (marker_cases ka i W u k K I Cr H ltac:(lia)) as (h & B & F & Wv).
 exact (own_okG ka i h B K F _ v Wv M Bd).
Qed.
End Profile.
(* Moving to the next row uses exactly three plain steps and one mark. *)
Lemma child_cf P l W :
 lin3e566_weight.childWeight P l W=factor P l*(cfL l 4 1*W).
Proof.
 unfold lin3e566_weight.childWeight,lin3h32_line.cfL.
 change (Z.of_nat 1) with 1. change (Z.of_nat (4-1)) with 3. rewrite Z.pow_1_r. ring.
Qed.
Theorem carried_up ka i W : (3<=ka)%nat -> carried ka i W ->
 carried ka (S i) (lin3e566_weight.childWeight (PL ka (S i)) (lamT i) W).
Proof.
 intros K (t & r & B & (Tr & B1 & Dv & Br & Rm) & Wv). rewrite child_cf.
 destruct (cf_size i 4 1 3 eq_refl ltac:(lia)) as (C & Cd).
 change (3*3+2)%nat with 11%nat in C. pose proof (gain_size i) as G.
 pose proof (vv_zz i) as V1. pose proof (vv_low i) as V2.
 set (cf:=cfL (lamT i) 4 1) in *. set (g:=gain0 (lamT i)) in *.
 exists (t+vv i*3)%nat,(r+(zz i+1)*11+(5*zz i+5))%nat,(g*(cf*B)). split.
 - assert (P0:1<=cf*B) by (clear - C B1;nia).
   split;[lia|]. split;[clear - P0 G;nia|]. split;[|split].
   + apply Z.divide_mul_r. rewrite lin3e93_sweep.p4plus. destruct Cd as [q1 Q1]. destruct Dv as [q2 Q2]. exists (q1*q2). rewrite Q1,Q2. ring.
   + rewrite (lin3e93_sweep.p4plus _ (5*zz i+5)),(lin3e93_sweep.p4plus r). replace (1048576*(g*(cf*B))) with ((1048576*B)*cf*g) by ring.
     apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia| |lia|lia]. apply Z.mul_le_mono_nonneg;lia.
   + replace (2*S i+11)%nat with (S (S (2*i+11))) by lia. rewrite !lin3e93_sweep.fourS,(lin3e93_sweep.p4plus t).
     pose proof (quad_le 4 (vv i*3) ltac:(lia)) as St. change (p4 4) with 256 in St.
     pose proof (lin3e93_sweep.four_pos (2*i+11)) as P1. pose proof (lin3e93_sweep.four_pos t) as P2.
     clear - Rm St P1 P2. cbn [zz]. nia.
 - intros h H. apply (waved_raise ka h (PL ka (S i)) (lamT i)).
   + pose proof (sizes_grow ka i) as Sg. pose proof (lin3e38_win.P2_u ka ltac:(lia) : 3*Z.of_nat (PL ka 1)=184*4^Z.of_nat ka-40) as P. pose proof (lK_Z ka ltac:(lia)) as L. unfold P0K in *. lia.
   + exact (waved_mul _ _ _ _ _ _ (Wv h H)).
Qed.
(* The root enters the table with the balance of its opening. The
   token gives the congruence and its factor the powers of four. *)
Lemma carried_first b ka : (3<=ka)%nat -> carried ka 0 (lin3h17_e546_gate.startMass b ka).
Proof.
 intro K. set (a:=lin3e368_origin.origin b).
 assert (A:(a=0 \/ a=1)%nat) by (unfold a;destruct b;cbn;auto).
 set (B:=273537564925*lin3e508_size.factorY (6-a) (2+(1-a))/15).
 assert (E:273537564925*lin3e508_size.factorY (6-a) (2+(1-a))=15*B) by (unfold B;destruct A as [->| ->];vm_compute;reflexivity).
 exists (17-2*a)%nat,56%nat,B. split.
 - unfold B. destruct A as [->| ->];repeat split;try lia;try (apply Z.mod_divide;[vm_compute;discriminate|vm_compute;reflexivity]);vm_compute;discriminate.
 - intros h W. pose proof (lin3e495_res.upper_mass ka (12-3*a) (1-a) (6-a) h ltac:(lia) ltac:(lia) ltac:(lia)) as M.
   rewrite E in M. apply (Gauss _ 15).
   + unfold waved,wave. match goal with |- (_ | ?x) => match type of M with (_ | ?y) => replace x with y;[exact M|] end end.
     unfold lin3h17_e546_gate.startMass,lin3e227_relay.balanceAt. fold a. change (lamT 0) with lam2. ring.
   + rewrite mZ_p4,p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
Qed.
End lin3ex6_wave.
