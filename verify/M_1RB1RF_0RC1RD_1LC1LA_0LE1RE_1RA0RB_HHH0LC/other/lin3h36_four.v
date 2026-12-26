From L3 Require lin3e302_positive lin3e40_w4.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h17_limit lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e238_range lin3e554_factor lin3e40_l3 lin3e39_inst lin3e9_inv lin3e237_amount lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h20_admt lin3h22_values lin3e516_digit lin3e41_fin lin3h31_third lin3e252_poly lin3e252_range lin3e252_link lin3e302_pure lin3e252_amount lin3h32_band.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Definition W4 (ka:nat) (c0:Z) : Z := factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c0*seed ka)).
Definition e4 (ka w:nat) : ldat := d4K ka (ka+9) (S (ka+9)) w.
Lemma lam3_sixteen : 16<=lam3.
Proof. rewrite lin3e252_poly.lam3_num. lia. Qed.
Lemma lam4_low : 4<=lamT 2.
Proof.
 rewrite lin3e252_link.lam4_eq. unfold lamNext,muL. pose proof lam3_sixteen as L.
 rewrite Z.pow_2_r. nia.
Qed.
Lemma vL_le l kp a b A B Wq : 2<=l -> 0<=Wq -> vL l kp a=A*Wq -> vL l kp b=B*Wq -> A<=B -> a<=b.
Proof.
 intros L W0 Ea Eb AB. unfold vL in *.
 assert (H:0<=(B-A)*Wq) by (apply Z.mul_nonneg_nonneg;lia).
 apply (Z.mul_le_mono_pos_l a b (l-1));[lia|]. lia.
Qed.
Lemma top_mass ka U' : (9<=ka<=17)%nat -> (4*(U'+9)+24<=811)%nat ->
 let X:=budget4 ka (budget3 ka (@core0 true ka U')) in
 vL (lamT 2) (kapT ka 2) X=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(wt U'*seed ka)) /\
 lin3e40_w4.lo4K ka<=X<=lin3e40_w4.M4K ka /\ 0<=factor (upperP ka) lam2*(wt U'*seed ka).
Proof.
 intros K HU X. assert (K6:(6<=ka)%nat) by lia. assert (K3:(3<=ka)%nat) by lia.
 pose proof (lin3h17_limit.origin_small ka (4*U'+24) ltac:(lia) ltac:(lia)) as H.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U' K6 H)) as [[Lo _] Sg].
 pose proof (triple_factor ka (@core0 true ka U') ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 assert (L3:0<=lo3K ka).
 { pose proof (lvg3_T ka K3) as (_ & _ & _ & L3 & _). exact L3. }
 assert (R9:2^1100*lam3*wt U'<=wt (U'+9)).
 { rewrite (wt_add U' 9). change (Z.of_nat 9) with 9.
   apply Z.mul_le_mono_nonneg_r;[pose proof (wt_pos U');lia|exact lam3_room]. }
 pose proof (third_room ka (wt U') _ (U'+9)%nat K HU T ltac:(lia) (wt_pos U') R9) as T4.
 pose proof (fourth_range ka _ K3 T4) as [B _].
 pose proof (fourth_factor ka (budget3 ka (@core0 true ka U')) K3) as F. cbv zeta in F.
 rewrite <-factor4L,T in F. rewrite T in Sg.
 split;[exact F|]. split;[exact B|exact Sg].
Qed.
Lemma base_sign ka : (9<=ka<=17)%nat -> 0<=factor (upperP ka) lam2*seed ka.
Proof.
 intro K. destruct (top_mass ka 0 K ltac:(lia)) as (_ & _ & Sg). pose proof (wt_pos 0) as W0.
 revert Sg W0. generalize (factor (upperP ka) lam2),(seed ka),(wt 0). intros f s w Sg W0.
 replace (f*(w*s)) with (w*(f*s)) in Sg by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) Sg).
Qed.
Lemma unit_sign ka : (9<=ka<=17)%nat -> 0<=factor (upstairs ka) lam3*(factor (upperP ka) lam2*seed ka).
Proof.
 intro K. pose proof (lin3e302_positive.factor_pos (upstairs ka) lam3 ltac:(pose proof lam3_sixteen;lia)).
 pose proof (base_sign ka K). apply Z.mul_nonneg_nonneg;lia.
Qed.
Lemma fourth_class ka c v : (9<=ka<=17)%nat -> (lam2^2 | c) ->
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*seed ka)) ->
 v mod mZ (ka+9)=lin3e40_w4.c4h ka.
Proof.
 intros K Dv M.
 pose proof (lin3e516_digit.class_divides (ka+9) (lamT 2) (kapT ka 2) (lin3e40_w4.c4h ka) v (hres4_T ka ltac:(lia)) four_coprime) as CD.
 assert (E:lin3e40_w4.c4h ka mod mZ (ka+9)=lin3e40_w4.c4h ka).
 { rewrite (c4h_eq ka). apply Z.mod_mod. unfold mZ. apply Z.pow_nonzero;lia. }
 rewrite E in CD. apply (proj2 CD). rewrite M.
 exact (mass_div4 ka _ _ _ _ ltac:(lia) Dv (lin3h20_admt.origin_digit ka ltac:(lia))).
Qed.
Lemma alg4 (f1 f2 s c c0:Z) : c*(f1*(f2*(c0*s)))=f1*(f2*(c*c0*s)).
Proof. ring. Qed.
