From L3 Require lin3e20_zone lin3e229_hit lin3e267_class lin3e267_law lin3e269_middle lin3e270_complete lin3e270_range lin3e27_geo lin3e302_pure lin3e302_slope lin3e35_hcr lin3e35_kap lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e40_w3 lin3e40_x lin3e41_tow lin3e508_dist lin3e510_size lin3e510_spans lin3e511_scale lin3e516_credit lin3e522_origin lin3e522_turn lin3e522_width lin3e538_size lin3e567_pair lin3e567_size lin3e581_paid lin3e581_range lin3e597_res lin3e93_sweep lin3e9_inv lin3ex6_clear lin3ex6_row lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3h40_row lin3h41_class lin3h41_ok lin3x17_mark lin3x34_cap lin3x34_four.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e35_hcr lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3h30_ladder lin3e39_inst lin3e508_dist lin3e20_zone lin3e9_inv lin3e302_pure lin3e27_geo lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_slope lin3e302_pure lin3e38_lvl lin3e39_ncfz lin3h32_line lin3e229_hit.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_law lin3h40_row.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e581_paid lin3e40_w3 lin3e40_x lin3e38_lvl lin3e39_inst lin3e267_class lin3e269_middle lin3e270_range lin3e567_pair lin3e522_origin lin3e522_turn lin3e567_size lin3e538_size lin3e522_width lin3e516_credit lin3e510_size lin3e511_scale lin3e508_dist lin3h41_class lin3ex6_clear lin3ex6_row.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation okG := lin3h32_line.okG.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation residue := lin3e267_law.residue.
Local Notation sizeAt := lin3e270_range.sizeAt.
Local Notation factor := lin3e302_pure.factor.
Local Notation spread := lin3e302_slope.spread.
Fixpoint zz (i:nat) : nat := match i with O => 74 | S n => 4*zz n+2 end.
Definition vv (i:nat) : nat := 2^(i+4).
Lemma lam_low i : 4<=lamT i. Proof. induction i as [|i IH];[vm_compute;discriminate|]. cbn [lamT]. unfold lamNext,muL. nia. Qed.
Lemma mu_low i : 13<=muL (lamT i). Proof. pose proof (lam_low i). unfold muL. lia. Qed.
Lemma lam_high i : lamT (S i)<=p4 (zz i).
Proof.
 induction i as [|i IH];[vm_compute;discriminate|]. change (lamT (S (S i))) with (lamNext (lamT (S i))). cbn [zz]. pose proof (lam_low (S i)) as L.
 rewrite Nat.add_comm,quad_plus. change (p4 2) with 16. replace (4*zz i)%nat with (zz i+zz i+(zz i+zz i))%nat by lia. rewrite !quad_plus.
 set (l:=lamT (S i)) in *. set (q:=p4 (zz i)) in *. unfold lamNext,muL. rewrite Z.pow_2_r.
 assert (A:0<=l*(4*l-3)<=4*(q*q)) by nia. transitivity ((4*(q*q))*(4*(q*q)));[apply Z.mul_le_mono_nonneg;lia|]. replace (4*(q*q)*(4*(q*q))) with (16*(q*q*(q*q))) by ring. lia.
Qed.
Lemma lam_div i : (p4 (vv i) | lamT (S i)).
Proof.
 induction i as [|i [q Q]].
 - exists (lamT 1/p4 16). vm_compute. reflexivity.
 - change (lamT (S (S i))) with (lamNext (lamT (S i))). unfold lamNext. rewrite Z.pow_2_r,Q.
   replace (vv (S i)) with (vv i+vv i)%nat by (unfold vv;cbn [Nat.add Nat.pow];lia). rewrite quad_plus.
   exists (q*muL (q*p4 (vv i))*(q*muL (q*p4 (vv i)))). ring.
Qed.
Lemma vv_low i : (16<=vv i)%nat. Proof. unfold vv. rewrite Nat.add_comm,Nat.pow_add_r. pose proof (Nat.pow_nonzero 2 i ltac:(lia)). change (2^4)%nat with 16%nat. lia. Qed.
Lemma vv_zz i : (vv i<=zz i)%nat. Proof. induction i as [|i IH];[vm_compute;lia|]. unfold vv in *. cbn [Nat.add Nat.pow zz] in *. lia. Qed.
Lemma zz_low i : (74<=zz i)%nat. Proof. induction i;cbn [zz];lia. Qed.
Lemma quad_pow a n : p4 a^Z.of_nat n=p4 (a*n).
Proof. rewrite !p4_eq,<-Z.pow_mul_r by lia. f_equal. lia. Qed.
Lemma cf_size i u k e : (k<=u)%nat -> (e=u-k)%nat -> (k<=2*e+2)%nat -> 1<=cfL (lamT (S i)) u k<=p4 ((zz i+1)*(3*e+2)) /\ (p4 (vv i*e) | cfL (lamT (S i)) u k).
Proof.
 intros H E K. pose proof (lam_low (S i)) as L. pose proof (mu_low (S i)) as Mu. pose proof (lam_high i) as U.
 unfold lin3h32_line.cfL. rewrite <-E.
 assert (A:1<=muL (lamT (S i))^Z.of_nat k<=p4 ((zz i+1)*k)).
 { split;[pose proof (Z.pow_pos_nonneg (muL (lamT (S i))) (Z.of_nat k) ltac:(lia) ltac:(lia));lia|]. rewrite <-quad_pow. apply Z.pow_le_mono_l. split;[lia|].
   rewrite Nat.add_1_r,quad_step. unfold muL. lia. }
 assert (B:1<=lamT (S i)^Z.of_nat e<=p4 (zz i*e)).
 { split;[pose proof (Z.pow_pos_nonneg (lamT (S i)) (Z.of_nat e) ltac:(lia) ltac:(lia));lia|]. rewrite <-quad_pow. apply Z.pow_le_mono_l. lia. }
 split;[split|].
 - revert A B. generalize (muL (lamT (S i))^Z.of_nat k),(lamT (S i)^Z.of_nat e). clear. intros. nia.
 - apply (Z.le_trans _ (p4 ((zz i+1)*k)*p4 (zz i*e))).
   + apply Z.mul_le_mono_nonneg;lia.
   + rewrite <-quad_plus. apply quad_le. clear - K. nia.
 - apply Z.divide_mul_r. destruct (lam_div i) as [q Q]. rewrite Q,Z.pow_mul_l,quad_pow. apply Z.divide_factor_r.
Qed.
Definition gain0 (l:Z) : Z := (1+4*l)*muL l^2+l*muL l^3+4*muL l*lamNext l.
Lemma factor_mod P l : exists z,factor P l=spread l*gain0 l+z*4^Z.of_nat P.
Proof.
 unfold factor,lin3e302_pure.multiplier. assert (F5:4^Z.of_nat (2*P+5)=1024*(4^Z.of_nat P*4^Z.of_nat P)).
 { replace (Z.of_nat (2*P+5)) with (5+(Z.of_nat P+Z.of_nat P)) by lia. rewrite !Z.pow_add_r by lia. reflexivity. }
 rewrite F5. generalize (4^Z.of_nat P). intro p. unfold lin3e302_slope.slope,gain0. cbv zeta. generalize (spread l),(muL l),(lamNext l). intros s m L.
 exists (s*((L-1)*2*(1024*p)*(128*p*(l*m^3)-(128*p+1+4*l)*m^2)+128*m^2-L*128*m^2)). ring.
Qed.
Lemma spread_split l : lamNext l-1=(l-1)*spread l. Proof. unfold lamNext,lin3e302_slope.spread,muL. ring. Qed.
Lemma gain_size i : 1<=gain0 (lamT (S i))<=p4 (5*zz i+5).
Proof.
 pose proof (lam_low (S i)) as L. pose proof (lam_high i) as U. set (l:=lamT (S i)) in *. set (q:=p4 (zz i)) in *.
 assert (M:1<=muL l<=4*l) by (unfold muL;lia). set (m:=muL l) in *.
 assert (M2:1<=m^2<=16*l^2) by (rewrite !Z.pow_2_r;nia).
 assert (M3:1<=m^3<=64*l^3) by (split;[pose proof (Z.pow_pos_nonneg m 3 ltac:(lia) ltac:(lia));lia|replace (64*l^3) with ((4*l)^3) by ring;apply Z.pow_le_mono_l;lia]).
 assert (N:1<=lamNext l<=16*l^4) by (unfold lamNext;fold m;replace ((l*m)^2) with (l^2*m^2) by ring;replace (16*l^4) with (l^2*(16*l^2)) by ring;assert (1<=l^2) by (rewrite Z.pow_2_r;nia);split;[nia|apply Z.mul_le_mono_nonneg_l;lia]).
 assert (P2:1<=l^2) by (rewrite Z.pow_2_r;nia). assert (P3:l^3=l*l^2) by ring. assert (P4:l^4=l*(l*l^2)) by ring. assert (P5:l^5=l*(l*(l*l^2))) by ring.
 split.
 - unfold gain0. fold m. assert (0<=(1+4*l)*m^2) by (apply Z.mul_nonneg_nonneg;lia). assert (0<=l*m^3) by (apply Z.mul_nonneg_nonneg;lia). assert (1<=m*lamNext l) by nia. lia.
 - apply (Z.le_trans _ (1024*l^5)).
   + unfold gain0. fold m.
     assert (X1:(1+4*l)*m^2<=(5*l)*(16*l^2)) by (apply Z.mul_le_mono_nonneg;lia).
     assert (X2:l*m^3<=l*(64*l^3)) by (apply Z.mul_le_mono_nonneg_l;lia).
     assert (X3:m*lamNext l<=(4*l)*(16*l^4)) by (apply Z.mul_le_mono_nonneg;lia).
     assert (Y1:l^2*l<=l^5) by (rewrite P5;nia). assert (Y2:l^4<=l^5) by (rewrite P5,P4;nia).
     replace ((5*l)*(16*l^2)) with (80*(l^2*l)) in X1 by ring. replace (l*(64*l^3)) with (64*l^4) in X2 by ring. replace ((4*l)*(16*l^4)) with (64*l^5) in X3 by ring. lia.
   + rewrite quad_plus. change (p4 5) with 1024. replace (5*zz i)%nat with (zz i*5)%nat by lia. rewrite <-quad_pow. change (Z.of_nat 5) with 5. fold q.
     pose proof (Z.pow_le_mono_l l q 5 ltac:(lia)). lia.
Qed.
Lemma waved_mul ka i h M B x : waved ka i h M B -> waved ka i h (x*M) (x*B).
Proof. intros [q Q]. exists (x*q). unfold wave in *. rewrite <-Z.mul_assoc,<-Q. ring. Qed.
Lemma waved_up ka i h M B : (S h<=sizeAt ka i)%nat -> waved ka i h M B -> waved ka (S i) h (factor (sizeAt ka i) (lamT (S i))*M) (gain0 (lamT (S i))*B).
Proof.
 intros H [q Q]. destruct (factor_mod (sizeAt ka i) (lamT (S i))) as [z Z0].
 assert (D:exists y,4^Z.of_nat (sizeAt ka i)=y*mZ h) by (exists (p4 (sizeAt ka i-S h));rewrite mZ_p4,<-p4_eq,(p4_split (S h) _ H);ring). destruct D as [y Y].
 exists (spread (lamT (S i))*gain0 (lamT (S i))*q+z*y*M). change (lamT (S (S i))) with (lamNext (lamT (S i))). rewrite Z0,Y,spread_split. unfold wave in *.
 transitivity (spread (lamT (S i))*gain0 (lamT (S i))*(q*mZ h)+z*y*M*mZ h);[|ring]. rewrite <-Q. ring.
Qed.
Definition roomy (i t r:nat) (B:Z) : Prop :=
 (4*i+20<=t<=r)%nat /\ 1<=B /\ (p4 t | B) /\ 1048576*B<=p4 r /\ p4 (2*i+20)*Z.of_nat (r+8*(zz i+1))<=p4 t /\ p4 (2*i+20)*powZ 10 i<=p4 t.
Definition carried (ka i:nat) (W:Z) : Prop := exists t r B,roomy i t r B /\ forall h,(2*S (h+2)<=P0K ka)%nat -> waved ka i h W B.
Lemma quad_above n : Z.of_nat n+1<=p4 n.
Proof. induction n as [|n IH];[vm_compute;discriminate|]. rewrite quad_step. lia. Qed.
Lemma quad_steep v e : (4<=v)%nat -> (1<=e)%nat -> 256*(Z.of_nat e+5)<=6*p4 (v*e).
Proof.
 intros V E. pose proof (quad_le (4*e) (v*e) ltac:(nia)) as Q. enough (256*(Z.of_nat e+5)<=6*p4 (4*e)) by lia. clear - E.
 induction E as [|e E IH];[vm_compute;discriminate|]. replace (4*S e)%nat with (S (S (S (S (4*e))))) by lia. rewrite !quad_step. lia.
Qed.
Lemma roomy_marker i t r B u k : roomy i t r B -> (3*k<=2*u+2)%nat -> (k<=u)%nat -> exists t' r',(t<=t')%nat /\ (t'<=r')%nat /\ (r+2<=r')%nat /\
 1<=cfL (lamT (S i)) u k*B /\ (p4 t' | cfL (lamT (S i)) u k*B) /\ 1048576*((1+4*lamT (S i))*(cfL (lamT (S i)) u k*B))<=p4 r' /\ p4 (2*i+20)*Z.of_nat r'<=p4 t' /\ p4 (2*i+20)*powZ 10 i<=p4 t'.
Proof.
 intros (Tr & B1 & Dv & Br & Rm & Tn) K KU. set (e:=(u-k)%nat). destruct (cf_size i u k e KU eq_refl ltac:(unfold e;lia)) as (C & Cd).
 pose proof (vv_zz i) as V1. pose proof (vv_low i) as V2. pose proof (lam_high i) as LH. pose proof (lam_low (S i)) as LL.
 exists (t+vv i*e)%nat,(r+(zz i+1)*(3*e+2)+(zz i+2))%nat. set (cf:=cfL (lamT (S i)) u k) in *.
 split;[lia|]. split;[nia|]. split;[lia|]. split;[nia|]. split;[|split;[|split]].
 - rewrite quad_plus. destruct Cd as [q1 Q1]. destruct Dv as [q2 Q2]. exists (q1*q2). rewrite Q1,Q2. ring.
 - rewrite !quad_plus. change (p4 2) with 16. replace (1048576*((1+4*lamT (S i))*(cf*B))) with ((1048576*B)*(cf*(1+4*lamT (S i)))) by ring.
   rewrite <-(Z.mul_assoc (p4 r)). apply Z.mul_le_mono_nonneg;[lia|exact Br|apply Z.mul_nonneg_nonneg;lia|]. apply Z.mul_le_mono_nonneg;lia.
 - assert (X:Z.of_nat (r+(zz i+1)*(3*e+2)+(zz i+2))<=Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+1)) by (clear;nia).
   assert (Y:Z.of_nat e+1<=p4 (vv i*e)) by (pose proof (quad_above (vv i*e)) as Q;clear - Q V2;nia).
   rewrite (quad_plus t). pose proof (quad_pos (2*i+20)) as P0. pose proof (quad_pos t) as P1.
   apply (Z.le_trans _ (p4 (2*i+20)*Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+1))).
   + rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;lia.
   + apply Z.mul_le_mono_nonneg;lia.
 - rewrite (quad_plus t). pose proof (quad_pos (vv i*e)) as P0. pose proof (quad_pos t). nia.
Qed.
Lemma p0_room ka t r : (6<=ka)%nat -> (12<=t<=ka)%nat -> 1048576*Z.of_nat r<=p4 t -> (t<=r)%nat -> (2*S (ka+r-1+2)<=P0K ka)%nat.
Proof.
 intros K T R H. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (quad_le t ka ltac:(lia)) as Q. pose proof (lin3e510_spans.scale_bound ka K) as S0. unfold P0K. lia.
Qed.
Lemma widths_all ka i : (6<=ka)%nat -> (i<=200+ka)%nat -> (2*S (childH ka i+2)<=P0K ka)%nat /\ (2*S (childH ka i)<=PbK ka)%nat /\ (childH ka i<=PL ka 2)%nat.
Proof.
 intros K I. pose proof (lin3x34_cap.len_wide (ka-6)) as L. replace (5+(ka-6))%nat with (ka-1)%nat in L by lia.
 unfold childH,span,PbK. cbn [PL]. unfold Pnx,PK,P0K,lK. lia.
Qed.
Lemma carry_mass ka i e W c v : dlam e=lamT (S i) -> dkap e=kapT ka (S i) -> massG e W c v -> vL (lamT (S i)) (kapT ka (S i)) v=c*W.
Proof. unfold massG. intros -> -> H. exact H. Qed.
Lemma valid_two ka cl i : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> (i=2%nat /\ cl=ucf3A \/ (3<=i)%nat /\ cl=ucb3) -> LvD (descriptor ka i cl (span ka i) 0 0 0).
Proof.
 intros K I Cl. destruct (widths_all ka i K ltac:(lia)) as (_ & W1 & W2). unfold childH in *.
 destruct Cl as [(-> & ->)|(I3 & ->)].
 - replace (span ka 2) with (ka+11)%nat by (unfold span;lia). exact (lin3e267_class.fifth_ok ka 0 0 0 ltac:(lia)).
 - apply lin3e267_class.valid_descriptor;[lia|lia|lia|exact (lin3e40_x.clsX_D _ (or_introl eq_refl))|].
   exact (lin3e270_complete.higher_windows ka i ltac:(lia) ltac:(lia)).
Qed.
Lemma marker_cases ka i W u k : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> carried ka i W -> (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 (exists t r B,(t<=ka)%nat /\ (2*i+10<=t)%nat /\ (12<=t<=r)%nat /\ fits i t r ((1+4*lamT (S i))*B) /\ fits i t r B /\ waved ka i (ka+r-1) (cfL (lamT (S i)) u k*W) B /\
   waved ka i (ka+r-1) (cfL (lamT (S i)) (S u) k*W) (lamT (S i)*B)) \/
 ((mZ (childH ka i) | (lamT (S i)-1)*0+15*0+cfL (lamT (S i)) u k*W) /\ (mZ (childH ka i) | cfL (lamT (S i)) (S u) k*W)).
Proof.
 intros K I (t & r & B & Rm & Wv) Hk Hu. destruct (roomy_marker i t r B u k Rm Hk Hu) as (t' & r' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
 destruct Rm as (Tr & _). pose proof (lam_low (S i)) as LL.
 assert (Next:cfL (lamT (S i)) (S u) k=lamT (S i)*cfL (lamT (S i)) u k).
 { unfold lin3h32_line.cfL. replace (Z.of_nat (S u-k)) with (Z.of_nat (u-k)+1) by lia. rewrite Z.pow_add_r,Z.pow_1_r by lia. ring. }
 set (cf:=cfL (lamT (S i)) u k) in *. rewrite Next.
 assert (Big:p4 12*p4 (2*i+8)=p4 (2*i+20)) by (rewrite <-quad_plus;f_equal;lia). change (p4 12) with 16777216 in Big.
 assert (Pw:0<=powZ 10 i) by (unfold powZ;apply Z.pow_nonneg;lia). pose proof (quad_pos (2*i+8)) as P8.
 destruct (le_dec (ka+2*i+9) t') as [Far|Near].
 - right. set (h:=childH ka i). destruct (widths_all ka i K ltac:(lia)) as (W0 & _ & _). fold h in W0.
   assert (Sh:S h=(ka+2*i+9)%nat) by (unfold h,childH,span;lia).
   assert (D0:(mZ h | cf*B)) by (rewrite mZ_p4;apply (Z.divide_trans _ (p4 t'));[rewrite (p4_split (S h) t' ltac:(lia));apply Z.divide_factor_l|exact A5]).
   assert (D1:(mZ h | cf*W)).
   { pose proof (waved_mul ka i h W B cf (Wv h W0)) as [q Q]. destruct D0 as [q0 Q0]. unfold wave in Q. rewrite Q0 in Q.
     exists (q-(lamT (S i)-1)*(87+30*p4 ka)*q0). rewrite Z.mul_sub_distr_r,<-Q. ring. }
   split;[destruct D1 as [q Q];exists q;lia|]. rewrite <-Z.mul_assoc. apply Z.divide_mul_r. exact D1.
 - left. set (t1:=Nat.min t' ka). exists t1,r',(cf*B).
   assert (T1:(t1<=ka)%nat) by lia. assert (T2:(2*i+12<=t1)%nat) by lia. assert (T3:(t1<=r')%nat) by lia.
   assert (T4:p4 t'<=p4 (2*i+8)*p4 t1) by (rewrite <-quad_plus;apply quad_le;lia).
   assert (Q1:1048576*Z.of_nat r'<=p4 t1).
   { rewrite <-Big in A7. apply (Z.mul_le_mono_pos_l _ _ (p4 (2*i+8)) P8). apply (Z.le_trans _ (p4 t'));[|exact T4].
     apply (Z.le_trans _ (16777216*p4 (2*i+8)*Z.of_nat r'));[|exact A7]. pose proof (Zle_0_nat r'). nia. }
   assert (Q2:1048576*powZ 10 i<=p4 t1).
   { rewrite <-Big in A8. apply (Z.mul_le_mono_pos_l _ _ (p4 (2*i+8)) P8). apply (Z.le_trans _ (p4 t'));[|exact T4].
     apply (Z.le_trans _ (16777216*p4 (2*i+8)*powZ 10 i));[|exact A8]. nia. }
   assert (Dv:(p4 t1 | cf*B)) by (apply (Z.divide_trans _ (p4 t'));[rewrite (p4_split t1 t' ltac:(lia));apply Z.divide_factor_l|exact A5]).
   pose proof (p0_room ka t1 r' K ltac:(lia) Q1 T3) as W0. pose proof (waved_mul ka i _ W B cf (Wv _ W0)) as Wc.
   split;[exact T1|]. split;[lia|]. split;[lia|]. split;[|split;[|split]].
   + split;[lia|]. split;[nia|]. split;[apply Z.divide_mul_r;exact Dv|]. split;[exact A6|]. split;[exact Q1|exact Q2].
   + split;[lia|]. split;[exact A4|]. split;[exact Dv|]. split;[nia|]. split;[exact Q1|exact Q2].
   + exact Wc.
   + rewrite <-Z.mul_assoc. apply waved_mul. exact Wc.
Qed.
Theorem carried_ok ka i cl h0 kc jc kk W u k v : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> (i=2%nat /\ cl=ucf3A \/ (3<=i)%nat /\ cl=ucb3) -> carried ka i W ->
 (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 let e:=descriptor ka i cl h0 kc jc kk in massG e W (cfL (dlam e) u k) v -> dlo e<=v<=dM e -> okG e v.
Proof.
 intros K I Cl Cr Hk Hu e M Bd. pose proof (carry_mass ka i e W _ v eq_refl eq_refl M) as M'.
 destruct (marker_cases ka i W u k K I Cr Hk Hu) as [(t & r & B & T1 & T2 & T3 & _ & F & Wv & _)|(D & _)].
 - exact (own_okG ka i t r B K ltac:(lia) T1 F T2 _ v Wv M' cl h0 kc jc kk Cl Bd).
 - destruct (widths_all ka i K ltac:(lia)) as (_ & W1 & W2). pose proof (valid_two ka cl i K I Cl) as HD.
   assert (Sp:(span ka i<=childH ka i)%nat) by (unfold childH;lia).
   assert (R:v mod mZ (span ka i)=residue ka (span ka i) i).
   { apply (upper_class ka i cl (childH ka i) 0 0 0 (span ka i) (cfL (lamT (S i)) u k*W) 1 v ltac:(lia) ltac:(lia)).
     - destruct D as [q Q]. exists (15*q*p4 (childH ka i-span ka i)). rewrite (mZ_p4 (childH ka i)),(p4_split (S (span ka i)) (S (childH ka i)) ltac:(lia)) in Q.
       replace (S (childH ka i)-S (span ka i))%nat with (childH ka i-span ka i)%nat in Q by lia. rewrite mZ_p4. lia.
     - unfold massG. cbn [dlam dkap lin3e267_class.descriptor]. rewrite M',Z.mul_1_l. reflexivity. }
   exact (lin3h41_ok.ok_class (descriptor ka i cl (span ka i) 0 0 0) v HD eq_refl eq_refl ltac:(change (4<=sizeAt ka i)%nat;pose proof (sizes_grow ka i);pose proof (P3_ka ka ltac:(lia));unfold sizeAt in *;lia) Bd R).
Qed.
Theorem carried_hit ka i cl h0 kc jc kk W u k b c d : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> carried ka i W -> (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 let e:=descriptor ka i cl h0 kc jc kk in massG e W (cfL (dlam e) u k) b -> massG e W (cfL (dlam e) (S u) k) c ->
 0<=hitY (dP e) b c d -> lin3e581_paid.accepts (dP e) (hitY (dP e) b c d).
Proof.
 intros K I Cr Hk Hu e Mb Mc Y. pose proof (carry_mass ka i e W _ b eq_refl eq_refl Mb) as Mb'. pose proof (carry_mass ka i e W _ c eq_refl eq_refl Mc) as Mc'.
 destruct (marker_cases ka i W u k K I Cr Hk Hu) as [(t & r & B & T1 & T2 & T3 & F & _ & Wv & Wn)|(D & Dn)].
 - replace ((1+4*lamT (S i))*B) with (B+4*(lamT (S i)*B)) in F by ring.
   exact (own_hit ka i t r B (lamT (S i)*B) K ltac:(lia) T1 F T2 _ _ b c d Wv Wn Mb' Mc' Y).
 - destruct (widths_all ka i K ltac:(lia)) as (_ & W1 & W2).
   assert (R:forall x w,(mZ (childH ka i) | x) -> vL (lamT (S i)) (kapT ka (S i)) w=x -> w mod mZ (childH ka i)=residue ka (childH ka i) i).
   { intros x w [q Q] E. apply (upper_class ka i cl (childH ka i) 0 0 0 (childH ka i) x 1 w ltac:(lia) W1).
     - exists (15*q). lia.
     - unfold massG. cbn [dlam dkap lin3e267_class.descriptor]. rewrite E,Z.mul_1_l. reflexivity. }
   assert (D':(mZ (childH ka i) | cfL (lamT (S i)) u k*W)) by (destruct D as [q Q];exists q;rewrite <-Q;ring).
   exact (lin3h40_row.upper_cert ka i b c d K ltac:(lia) W1 W2 (R _ _ D' Mb') (R _ _ Dn Mc') Y).
Qed.
Theorem carried_up ka i W u k : (6<=ka)%nat -> carried ka i W -> (3*k<=2*u+2)%nat -> (k<u)%nat ->
 carried ka (S i) (factor (sizeAt ka i) (lamT (S i))*(cfL (lamT (S i)) u k*W)).
Proof.
 intros K (t & r & B & (Tr & B1 & Dv & Br & Rm & Tn) & Wv) Hk Hu. set (e:=(u-k)%nat). assert (E1:(1<=e)%nat) by (unfold e;lia).
 destruct (cf_size i u k e ltac:(lia) eq_refl ltac:(unfold e;lia)) as (C & Cd). pose proof (gain_size i) as G.
 pose proof (vv_zz i) as V1. pose proof (vv_low i) as V2. set (cf:=cfL (lamT (S i)) u k) in *. set (g:=gain0 (lamT (S i))) in *.
 exists (t+vv i*e)%nat,(r+(zz i+1)*(3*e+2)+(5*zz i+5))%nat,(g*(cf*B)). split.
 - assert (V3:(16*1<=vv i*e)%nat) by (apply Nat.mul_le_mono;lia).
   assert (Zz:(vv i*e<=(zz i+1)*(3*e+2))%nat) by (apply Nat.mul_le_mono;lia).
   assert (P0:1<=cf*B) by (clear - C B1;nia).
   split;[lia|]. split;[clear - P0 G;nia|]. split;[|split;[|split]].
   + apply Z.divide_mul_r. rewrite quad_plus. destruct Cd as [q1 Q1]. destruct Dv as [q2 Q2]. exists (q1*q2). rewrite Q1,Q2. ring.
   + rewrite (quad_plus _ (5*zz i+5)),(quad_plus r). replace (1048576*(g*(cf*B))) with ((1048576*B)*cf*g) by ring.
     apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia| |lia|lia]. apply Z.mul_le_mono_nonneg;lia.
   + replace (2*S i+20)%nat with (S (S (2*i+20))) by lia. rewrite !quad_step,(quad_plus t). pose proof (quad_steep (vv i) e ltac:(lia) E1) as St.
     pose proof (quad_pos (2*i+20)) as P1. pose proof (quad_pos (vv i*e)) as P2.
     assert (X:Z.of_nat (r+(zz i+1)*(3*e+2)+(5*zz i+5)+8*(zz (S i)+1))<=Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+5)) by (cbn [zz];clear;nia).
     apply (Z.le_trans _ (16*p4 (2*i+20)*(Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+5)))).
     * replace (4*(4*p4 (2*i+20))) with (16*p4 (2*i+20)) by ring. apply Z.mul_le_mono_nonneg_l;lia.
     * replace (16*p4 (2*i+20)*(Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+5))) with (p4 (2*i+20)*Z.of_nat (r+8*(zz i+1))*(16*(Z.of_nat e+5))) by ring.
       apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact Rm|lia|lia].
   + replace (2*S i+20)%nat with (S (S (2*i+20))) by lia. rewrite !quad_step,(quad_plus t). pose proof (quad_le 16 (vv i*e) ltac:(lia)) as Q. change (p4 16) with 4294967296 in Q.
     assert (Pn:powZ 10 (S i)=10*powZ 10 i) by (unfold powZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity). rewrite Pn.
     pose proof (quad_pos (2*i+20)) as P1. pose proof (quad_pos t) as P3. assert (Pw:0<=powZ 10 i) by (unfold powZ;apply Z.pow_nonneg;lia).
     replace (4*(4*p4 (2*i+20))*(10*powZ 10 i)) with (p4 (2*i+20)*powZ 10 i*160) by ring.
     apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact Tn|lia|lia].
 - intros h H. apply waved_up.
   + pose proof (sizes_grow ka i) as Sg. pose proof (P3_u ka ltac:(lia)) as P. pose proof (lK_Z ka ltac:(lia)) as L. unfold sizeAt,P0K in *. lia.
   + apply waved_mul. exact (Wv h H).
Qed.
Lemma carried_mul_eq ka i W V : W=V -> carried ka i W -> carried ka i V. Proof. intros ->. exact (fun x=>x). Qed.
Lemma three_wave ka a b j h : (6<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat -> (15 | lin3x34_four.walkO (2+2*a) b j) ->
 waved ka 1 h (lin3x34_four.massF ka a b j) (lin3x34_four.walkO (2+2*a) b j/15).
Proof.
 intros K W D. destruct (lin3e597_res.lift_regular ka a b j (h+2) K W) as (u & z & _ & R). cbv zeta in R.
 rewrite (lin3x34_four.mass_four ka a b j K),lin3x17_mark.mZ_two in R. set (w:=lin3x34_four.walkO (2+2*a) b j) in *.
 assert (S0:muL (lamT 2)^Z.of_nat j*tilt ka a b=16336*((87+30*p4 ka)*w)).
 { transitivity ((87+30*p4 ka)*walkScale (2+2*a) b j);[unfold tilt,variation,walkScale,scaled4,stretched;ring|].
   unfold w. rewrite lin3x34_four.walk_scaleO. ring. }
 rewrite S0 in R. set (m:=lin3x34_four.massF ka a b j) in *.
 assert (Q:(mZ h | 15*m+(lamT 2-1)*((87+30*p4 ka)*w))).
 { apply (Gauss _ 1021).
   - exists z. apply (Z.mul_reg_l _ _ 16);[lia|]. transitivity (15*(16336*m)+(lamT 2-1)*(16336*((87+30*p4 ka)*w)));[ring|]. rewrite R. ring.
   - rewrite mZ_p4,p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity. }
 destruct D as [q D]. rewrite D in *. rewrite Z.div_mul by lia. unfold waved,wave.
 apply (Gauss _ 15).
 - destruct Q as [y Y]. exists y. rewrite <-Y. ring.
 - rewrite mZ_p4,p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
Qed.
Lemma quad_base d : (8<=d)%nat -> 768*(12000+439*Z.of_nat d)<=p4 (8*d-46).
Proof.
 intro D. induction D as [|d D IH];[vm_compute;discriminate|]. replace (8*S d-46)%nat with (S (S (S (S (S (S (S (S (8*d-46)))))))))%nat by lia. rewrite !quad_step. lia.
Qed.
Lemma mass_alg1 c f g x y : c*(f*(g*(x*y)))=f*(g*((c*x)*y)). Proof. ring. Qed.
Lemma mass_alg2 m f g x w y : f*(g*((m*(x*w))*y))=m*(f*(x*(g*(w*y)))). Proof. ring. Qed.
Theorem carried_four ka c0 u k : (6<=ka)%nat -> lin3x34_cap.deepUnit c0 -> (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 carried ka 2 (factor (sizeAt ka 1) (lamT 2)*(cfL (lamT 2) u k*lin3h36_four.W4 ka c0)).
Proof.
 intros K Du Hk Hu. destruct (lin3x34_cap.occ_cf c0 u k Du Hk) as (a & b & j & H & E).
 set (d:=(2+2*a)%nat). pose proof (lin3x34_four.walk_sizeO d b j) as (S1 & S2). pose proof (lin3x34_four.walk_shapeO d b j) as (D15 & Dt). pose proof (gain_size 1) as G.
 set (rw:=walkWidth d b j) in *. set (w:=lin3x34_four.walkO d b j) in *. set (g:=gain0 (lamT 2)) in *. change (5*zz 1+5)%nat with 1495%nat in G.
 exists (lin3x34_four.spanO d),(rw+1+1495)%nat,(g*(w/15)). split.
 - destruct D15 as [q Q]. rewrite Q,Z.div_mul by lia. assert (Q1:1<=q) by lia.
   assert (Rw:(lin3x34_four.spanO d<=rw<=712+439*d)%nat).
   { unfold rw,walkWidth,width4,lin3x34_four.spanO. unfold ageWidth,reach_width,widthR,spanT. lia. }
   unfold roomy. split;[unfold lin3x34_four.spanO in *;unfold d;lia|]. split;[clear - Q1 G;nia|]. split;[|split;[|split]].
   + apply Z.divide_mul_r. apply (Gauss _ 15);[destruct Dt as [x X];exists x;rewrite <-X,Q;ring|]. rewrite p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
   + rewrite (quad_plus _ 1495),(quad_plus rw 1). change (p4 1) with 4. replace (1048576*(g*q)) with ((1048576*q)*g) by ring. apply Z.mul_le_mono_nonneg;lia.
   + change (zz 2) with 1194%nat. pose proof (quad_base d ltac:(unfold d;lia)) as Qb.
     replace (lin3x34_four.spanO d) with (24+(36+(8*d-46)))%nat by (unfold lin3x34_four.spanO,d;lia). change (2*2+20)%nat with 24%nat. rewrite (quad_plus 24),(quad_plus 36).
     pose proof (quad_pos 24). pose proof (quad_le 0 36 ltac:(lia)) as Q0. change (p4 0) with 1 in Q0. apply Z.mul_le_mono_nonneg_l;[lia|].
     assert (Y:Z.of_nat (rw+1+1495+8*(1194+1))<=768*(12000+439*Z.of_nat d)) by lia. clear - Y Qb Q0. nia.
   + change (2*2+20)%nat with 24%nat. change (powZ 10 2) with 100. pose proof (quad_le 28 (lin3x34_four.spanO d) ltac:(unfold lin3x34_four.spanO,d;lia)) as Qq.
     rewrite (quad_plus 24 4 : p4 28=_) in Qq. change (p4 4) with 256 in Qq. pose proof (quad_pos 24). lia.
 - intros h W0. pose proof (three_wave ka a b j h K W0 D15) as T. fold d in T. fold w in T.
   assert (M:cfL (lamT 2) u k*lin3h36_four.W4 ka c0=lin3x34_four.massF ka a b j).
   { unfold lin3h36_four.W4,lin3x34_four.massF. rewrite mass_alg1,E,(lin3h32_rows.cf_coef (a+b) b) by lia. unfold lin3h32_rows.W2. apply mass_alg2. }
   rewrite M. apply (waved_up ka 1);[|exact T].
   pose proof (sizes_grow ka 1) as Sg. pose proof (P3_u ka ltac:(lia)) as P. pose proof (lK_Z ka ltac:(lia)) as L. unfold sizeAt,P0K in *. lia.
Qed.
