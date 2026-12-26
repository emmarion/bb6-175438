From L3 Require lin3e305_room lin3e311_kappa lin3e40_w4 lin3e550_scale.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e238_range lin3e554_factor lin3e40_l3 lin3e39_inst lin3e237_amount lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3h20_admt lin3h22_values lin3e41_fin lin3e252_formula lin3e252_range lin3e302_pure lin3e38_lvl lin3e252_amount lin3h32_band.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four.
Local Open Scope Z_scope.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
From L3 Require Import lin3h32_band lin3h36_four lin3h41_four lin3h43_limit.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Definition nineW : nat := Z.to_nat 54312.
Lemma nineW_val : Z.of_nat nineW=54312.
Proof. unfold nineW. apply Z2Nat.id. lia. Qed.
Theorem nine_window Q : (Q<=nineW)%nat -> RL 9%nat Q.
Proof. intro H. apply nine_limit. pose proof nineW_val. lia. Qed.
Lemma third_roomL ka c u0 U : (9<=ka<=17)%nat -> RL ka (4*U+24)%nat -> @massAt true ka c u0 -> 0<=u0 -> 0<c ->
 2^1100*lam3*c<=wt U -> tiny4 ka u0.
Proof.
 intros K H E U0 C0 CU. assert (K6:(6<=ka)%nat) by lia.
 pose proof (kap3_positive ka ltac:(lia)) as J.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U K6 H)) as [[_ Hi] _].
 pose proof (triple_factor ka (@core0 true ka U) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 split;[exact U0|]. split;[exact J|].
 pose proof (m3_quarter ka) as Q4.
 unfold massAt in E. revert E T.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)). generalize (factor (upperP ka) lam2).
 intros f m E T.
 assert (V1:kap3K ka<=vL lam3 (kap3K ka) u0) by (unfold vL;pose proof lam3_four;nia).
 assert (Y:0<=f*m).
 { replace (f*(c*m)) with (c*(f*m)) in E by ring. apply (proj1 (Z.mul_nonneg_cancel_l _ _ C0)). lia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y CU) as A.
 replace (2^1100*lam3*c*(f*m)) with (2^1100*lam3*(f*(c*m))) in A by ring.
 replace (wt U*(f*m)) with (f*(wt U*m)) in A by ring. rewrite <-E,<-T in A. unfold vL in A at 2.
 exact (room4 _ _ _ _ _ J V1 A Hi Q4).
Qed.
Lemma top_massL ka U' : (9<=ka<=17)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 let X:=budget4 ka (budget3 ka (@core0 true ka U')) in
 vL (lamT 2) (kapT ka 2) X=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(wt U'*seed ka)) /\
 lin3e40_w4.lo4K ka<=X<=lin3e40_w4.M4K ka /\ 0<=factor (upperP ka) lam2*(wt U'*seed ka).
Proof.
 intros K H H9 X. assert (K6:(6<=ka)%nat) by lia. assert (K3:(3<=ka)%nat) by lia.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U' K6 H)) as [[Lo _] Sg].
 pose proof (triple_factor ka (@core0 true ka U') ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 assert (L3:0<=lo3K ka).
 { pose proof (lvg3_T ka K3) as (_ & _ & _ & L3 & _). exact L3. }
 assert (R9:2^1100*lam3*wt U'<=wt (U'+9)).
 { rewrite (wt_add U' 9). change (Z.of_nat 9) with 9.
   apply Z.mul_le_mono_nonneg_r;[pose proof (wt_pos U');lia|exact lam3_room]. }
 pose proof (third_roomL ka (wt U') _ (U'+9)%nat K H9 T ltac:(lia) (wt_pos U') R9) as T4.
 pose proof (fourth_range ka _ K3 T4) as [B _].
 pose proof (fourth_factor ka (budget3 ka (@core0 true ka U')) K3) as F. cbv zeta in F.
 rewrite <-factor4L,T in F. rewrite T in Sg.
 split;[exact F|]. split;[exact B|exact Sg].
Qed.
Lemma four_smallL ka U' C B : (9<=ka<=17)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat -> 0<=C -> 0<=B ->
 2^40*lamT 2^8*(B*C)<=wt U' ->
 2^39*(lamT 2^7*(C*(factor (upstairs ka) lam3*(factor (upperP ka) lam2*seed ka))))*B<=4^Z.of_nat (PL ka 3).
Proof.
 intros K H H9 C0 B0 Top.
 destruct (top_massL ka U' K H H9) as (MX & BX & _). cbv zeta in MX,BX.
 pose proof (unit_sign ka K) as Sg. pose proof (lam_low 2) as L.
 set (X:=budget4 ka _) in *. set (P:=PL ka 3) in *.
 assert (L00:0<=lin3e40_w4.lo4K ka).
 { pose proof (lin3e40_w4.lvg4_K ka ltac:(lia)) as (_ & _ & _ & X0 & _). exact X0. }
 assert (PA:1<=4^Z.of_nat P) by (apply (Z.pow_le_mono_r 4 0);lia).
 assert (BM:4*X<=4^Z.of_nat P).
 { unfold lin3e40_w4.M4K in BX. fold P in BX.
   pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia. }
 pose proof (lin3e311_kappa.next_constant ka 1 ltac:(lia) (lin3e311_kappa.next_constant ka 0 ltac:(lia) (lin3e550_scale.root_constant ka ltac:(lia)))) as KS.
 unfold lin3e305_room.row_scale in KS. change (PL ka 3) with P in KS.
 revert MX Sg KS. generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka),(kapT ka 2). intros f1 f2 s k MX Sg KS.
 set (l:=lamT 2) in *.
 assert (A1:2^40*l^8*(B*C)*(f1*(f2*s))<=wt U'*(f1*(f2*s))) by (apply Z.mul_le_mono_nonneg_r;[exact Sg|exact Top]).
 assert (A2:2*(l*(2^39*(l^7*(C*(f1*(f2*s))))*B))=2^40*l^8*(B*C)*(f1*(f2*s))) by ring.
 assert (A3:vL l k X=wt U'*(f1*(f2*s))) by (rewrite MX;ring).
 assert (A4:vL l k X<=2*(l*4^Z.of_nat P)).
 { unfold vL. assert ((l-1)*X<=l*4^Z.of_nat P) by (apply Z.mul_le_mono_nonneg;lia). lia. }
 apply (Z.mul_le_mono_pos_l _ _ l);lia.
Qed.
