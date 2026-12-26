(* lin3xx1_rest (lin3xx1, 2026-12-25): THE REST AT THE ROOT IN CLOSED FORM, AND ITS 2-ADIC RESIDUE.
   value_two_adic : every root value valueAt (lowD k 3) (due k 0) u j with 16 (u - j) <= pK has 2^(16(u-j)) | 3 value + 1192 4^k + 23
                    (lin3xx0_contact.contact_two_adic is the case u = C, j = (C+1)/2; same proof, any date).
   rest_form      : at C = 3 mod 4 with 24 X < A and 15 A <= 472 X (A = 12P + 16 + 4x, X = 4^P), the cascade of rung 0 does not move (n = P), and
                    restAt k = 1024 X^2 - 128 X (x - b) - 32 X + b + 4c + 9P + 14 > 0, where b, c are the root's prices exitPay k (2d+1) (d+1), exitPay k (2d+2) (d+1), C = 2d + 3.
   rest_two_adic  : so 2^(8(C-3)) divides 3 restAt k + 4304 4^k + 433.  PROVED. *)
From Coq Require Import Arith ZArith NArith Lia Znumtheory.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e223_place lin3e671_law lin3e668_law lin3e557_fields lin3e9_inv lin3e9_unit lin3e27_merge lin3b1_jump.
From L3 Require lin3xx0_contact lin3xx0_root lin3xw8_root lin3xv7_root lin3e573_order lin3e555_order lin3e257_measured lin3e504_hist lin3e259_index lin3e41_tow lin3e27_geo lin3e38_k2
 lin3e35_hcr lin3e83_law lin3e669_origin lin3e505_pay lin3e722_price lin3i24_root lin3e720_law lin3e507_seq lin3e271_full lin3e227_upper lin3e38_sz lin3e39_sz lin3e42_fast
 lin3xu2_core lin3xu2_fall lin3e775_law lin3e775_clock lin3e775_seed lin3e775_walk lin3e775_bill lin3e774_residue lin3e772_index lin3xu9_price lin3xu3_num lin3x05_guard lin3x05_one lin3ex5_tie lin3e17_law lin3e722_cap lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lam2 := lin3e27_geo.lam2.
Local Notation val k u j := (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u j).
Lemma t2g k u j : (7<=k)%nat -> (j<=u)%nat ->
 lin3e573_order.capital (lin3e257_measured.lowD k 3) (val k u j)=lin3e555_order.gainAt (lin3e41_tow.dlam (lin3e257_measured.lowD k 3)) u j*lin3e573_order.capital (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0).
Proof. intros K J. exact (lin3e573_order.mass_mark (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u j (lin3xx0_contact.t1 k ltac:(lia)) J). Qed.
Lemma t3g k u j : lin3e573_order.capital (lin3e257_measured.lowD k 3) (val k u j)=(lam2-1)*val k u j+lin3e38_k2.kap2K k.
Proof. unfold lin3e573_order.capital,lin3e27_geo.vL. rewrite lin3xx0_contact.mm2,lin3xx0_contact.mm3. reflexivity. Qed.
Lemma cap_gen k u j : (7<=k)%nat -> (j<=u)%nat -> (2^(16*Z.of_nat (u-j)) | lin3e38_k2.kap2K k+(lam2-1)*val k u j).
Proof.
 intros K J. pose proof (t2g k u j K J) as M. rewrite t3g,lin3xx0_contact.mm2 in M. unfold lin3e555_order.gainAt in M.
 rewrite Z.add_comm,M. apply lin3xx0_contact.lam_div. lia.
Qed.
Theorem value_two_adic k u j : (7<=k)%nat -> (j<=u)%nat -> 16*Z.of_nat (u-j)<=lin3e83_law.pK k ->
 (2^(16*Z.of_nat (u-j)) | 3*val k u j+1192*4^Z.of_nat k+23).
Proof.
 intros K J Ra. set (a:=Z.of_nat (u-j)) in *. pose proof (cap_gen k u j K J) as D1. fold a in D1.
 destruct (lin3xx0_contact.kap_lin k (val k u j) ltac:(lia)) as (CON & Con & Kl). rewrite Kl in D1. clear Kl.
 apply Gauss in D1;[|apply lin3xx0_root.odd_rel;[lia|reflexivity]].
 pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu.
 assert (Pb:Z.of_nat (PbK k)=lin3e83_law.pK k+1) by (unfold PbK,lin3e83_law.pK;lia).
 assert (PKz:Z.of_nat (PK k)=2*lin3e83_law.pK k+2) by (unfold PK,lin3e83_law.pK;lia).
 set (B:=12240*4^Z.of_nat (S (PK k))+2040*4^Z.of_nat (S (2*PK k+3))-510*4^Z.of_nat (S (2*PK k+4))+30600*2^Z.of_nat (PbK k)).
 assert (Big:(2^(16*a) | B)).
 { assert (G:forall n,16*a<=2*n -> 0<=n -> (2^(16*a) | 4^n)) by (intros n H N;rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   unfold B. apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r.
   - apply G;lia. - apply G;lia. - apply G;lia. - apply lin3ex5_tie.pow2_div. lia. }
 assert (Cr:lin3e35_hcr.crK k=1020*2^Z.of_nat (PbK k)+17170*4^Z.of_nat k-1819) by reflexivity.
 assert (D2:(2^(16*a) | 255*(3*val k u j+1192*4^Z.of_nat k+23))).
 { assert (Q:255*(3*val k u j+1192*4^Z.of_nat k+23)=3*(255*(val k u j-4-CON)+10*lin3e35_hcr.crK k)-B) by (unfold B;exact (lin3xx0_contact.ident _ _ _ _ _ _ _ CON _ Con Pu Cr)).
   rewrite Q. apply Z.divide_sub_r;[apply Z.divide_mul_r;exact D1|exact Big]. }
 apply Gauss in D2;[exact D2|apply lin3xx0_root.odd_rel;[lia|reflexivity]].
Qed.
Lemma exit_val k Q j : (6<=k)%nat -> lin3e505_pay.exitPay k Q j=val k Q j.
Proof. intro K. rewrite (lin3e669_origin.bottom_price k Q j K). exact (eq_sym (lin3e505_pay.mark_out k Q j K)). Qed.
(* ---- the closed form of the rest *)
Lemma seek_neg p T v : T<0 -> lin3e775_clock.seek (S p) T v=(S p,T,v).
Proof. intro H. cbn [lin3e775_clock.seek]. destruct (Z.ltb_spec T 0);[reflexivity|lia]. Qed.
Lemma seek_any n T v : (1<=n)%nat -> T<0 -> lin3e775_clock.seek n T v=(n,T,v).
Proof. intros N H. destruct n as [|p];[lia|exact (seek_neg p T v H)]. Qed.
Local Notation scale := lin3e774_residue.scale.
Section Rest.
Variable k : nat.
Local Notation P := (upperP k).
Local Notation C := (rootDate k).
Local Notation x := (lin3x05_guard.contact k).
Local Notation X := (4^Z.of_nat P).
Local Notation d := (rootAge (S (finalCall C))).
Local Notation b := (lin3e505_pay.exitPay k (2*d+1) (S d)).
Local Notation c := (lin3e505_pay.exitPay k (2*d+2) (S d)).
Definition restForm : Z := 1024*(X*X)-128*X*(x-b)-32*X+b+4*c+9*Z.of_nat P+14.
Local Opaque lin3e505_pay.exitPay lin3e671_law.rootDate lin3x05_guard.contact upperP lin3e720_land.slots lin3e573_order.valueAt.
Theorem rest_form : (7<=k)%nat -> (C mod 4=3)%nat -> 24*X<12*Z.of_nat P+16+4*x -> 15*(12*Z.of_nat P+16+4*x)<=472*X ->
 Z.of_N (lin3xw8_root.restAt k)=restForm /\ 0<restForm.
Proof.
 intros K M Lo Hi.
 assert (Ls:lin3e775_seed.lowStart P x<0) by (clear - Lo;unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt,scale;lia).
 assert (Odd:(C mod 2=1)%nat) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k C K Dt L12 M) as (_ & (B0 & B1 & _) & (C0 & C1 & _)).
 pose proof (lin3i24_root.third_slots k C ltac:(lia) L12 M) as S3. cbv zeta in S3.
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.UK_R P Rg) as UE. pose proof (lin3e38_sz.Cw_R P Rg) as CwE.
 pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e39_sz.OGPE_R P Rg) as OP.
 pose proof (lin3xu3_num.need_form P Rg Ch) as Nd. pose proof (lin3e722_cap.og_full P RA) as OG. cbv zeta in OG.
 pose proof (proj1 Rg) as Big.
 assert (Xp:0<X) by (apply Z.pow_pos_nonneg;lia).
 assert (Sc:scale P=X) by reflexivity.
 assert (S1:scale (S P)=4*X) by (unfold scale;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
 assert (E2:16*4^Z.of_nat (P+P-2)=X*X) by (replace (Z.of_nat (P+P-2)) with (Z.of_nat P+Z.of_nat P-2) by lia;rewrite <-Z.pow_add_r by lia;
   replace (Z.of_nat P+Z.of_nat P) with (2+(Z.of_nat P+Z.of_nat P-2)) at 2 by ring;rewrite Z.pow_add_r by lia;reflexivity).
 assert (E3:4*4^Z.of_nat (2*S P-3)=X*X) by (replace (Z.of_nat (2*S P-3)) with (Z.of_nat P+Z.of_nat P-1) by lia;rewrite <-Z.pow_add_r by lia;
   replace (Z.of_nat P+Z.of_nat P) with (1+(Z.of_nat P+Z.of_nat P-1)) at 2 by ring;rewrite Z.pow_add_r by lia;reflexivity).
 destruct (lin3xu9_price.cost_sum P P (lin3e775_seed.lowStart P x) ltac:(lia)) as (_ & _ & _ & Cs).
 replace (P+P+2)%nat with (2*P+2)%nat in Cs by lia.
 assert (Fm:restForm=Z.of_N (lin3e720_law.placed k (S (finalCall C)))-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P x)).
 { unfold lin3e720_law.placed. change (lin3e507_seq.fee k d) with (lin3e271_full.train_cost P b c). unfold lin3e271_full.train_cost,gz.
   assert (G0:0<=(128*X+1)*b+OGc (S P) (KR P) true) by (assert (0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;lia);assert (0<=X*X) by (apply Z.mul_nonneg_nonneg;lia);lia). rewrite (Z2N.id _ G0).
   unfold lin3e775_walk.shortCost,lin3e775_walk.shortE in *. unfold lin3e775_bill.evenValue,lin3e775_bill.afterValue in *.
   unfold PEc in OP. rewrite CwE,KE in OP. replace (S P-1)%nat with P in OP by lia.
   unfold lin3e227_upper.tollL. rewrite UE,KE. cbn [hdd Z.of_nat] in *. rewrite KE in G0,OG.
   assert (X5:1000<=X) by (pose proof (Z.pow_le_mono_r 4 5 (Z.of_nat P) ltac:(lia) ltac:(lia));lia).
   assert (XX:1000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (XL:3*(X*Z.of_N (LpN P))=4*(X*X)-X) by (replace (3*(X*Z.of_N (LpN P))) with (X*(3*Z.of_N (LpN P))) by ring;rewrite LA;ring).
   assert (L2:3*Z.of_N (LpN (2*P+2))=64*(X*X)-1).
   { pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E. replace (Z.of_nat (S (2*P+2))) with (3+(Z.of_nat P+Z.of_nat P)) in E by lia.
     rewrite !Z.pow_add_r in E by lia. change (4^3) with 64 in E. lia. }
   assert (B0':0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;lia).
   rewrite Z2N.id by lia. rewrite S1 in *. rewrite Sc in Nd. unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt,scale in *.
   unfold restForm. clear - OP Cs E2 E3 XL L2 Nd LA. lia. }
 assert (Pos:0<restForm).
 { assert (X5:1000<=X) by (pose proof (Z.pow_le_mono_r 4 5 (Z.of_nat P) ltac:(lia) ltac:(lia));lia).
   assert (XX:1000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (Xb:0<=X*b) by (apply Z.mul_nonneg_nonneg;lia).
   assert (Xx:X*(60*x)<=X*(472*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
   unfold restForm. clear - XX Xb Xx B0 C0 X0. lia. }
 split;[|exact Pos].
 unfold lin3xw8_root.restAt. rewrite S3. unfold lin3xu2_core.cascade,lin3e775_law.priceSeek.
 rewrite (seek_any P _ _ ltac:(lia) Ls). cbn [lin3xu2_fall.later]. rewrite Nat.sub_diag,Nat.add_0_r.
 rewrite Z2N.id by lia. exact (eq_sym Fm).
Qed.
End Rest.
(* the window of the odd root date, with both bounds of lin3exg_class.a_range *)
Lemma odd_window2 k : (7<=k)%nat -> (rootDate k mod 2=1)%nat -> exists a,20*Z.of_nat k+1000<=a /\ 16*a+18<=lin3e83_law.pK k /\ Z.of_nat (rootDate k)=2*a+1.
Proof.
 intros K Odd. destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as Dt. destruct (lin3exg_class.a_range k a ev K ltac:(lia) W) as (Ra0 & Ra).
 exists a. split;[exact Ra0|]. split;[exact Ra|]. clear W. destruct ev.
 - exfalso. rewrite Dt in Odd. replace (2*a+0) with (2*a) in Odd by ring.
   rewrite Z2Nat.inj_mul in Odd by lia. change (Z.to_nat 2) with 2%nat in Odd. rewrite Nat.mul_comm,Nat.Div0.mod_mul in Odd. discriminate.
 - rewrite Dt. lia.
Qed.
Theorem rest_two_adic k : (7<=k)%nat -> (rootDate k mod 4=3)%nat ->
 let d:=rootAge (S (finalCall (rootDate k))) in Z.of_nat (rootDate k)=2*Z.of_nat d+3 /\ 20*Z.of_nat k+999<=Z.of_nat d /\ 16*Z.of_nat d+34<=lin3e83_law.pK k /\
 (2^(16*Z.of_nat d) | 3*restForm k+4304*4^Z.of_nat k+433).
Proof.
 intros K M d. pose proof (lin3x05_one.root_large k K) as L12.
 assert (Odd:(rootDate k mod 2=1)%nat) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 destruct (lin3e722_price.last_dates (rootDate k) L12 M) as (D2 & CE). fold d in D2,CE.
 destruct (odd_window2 k K Odd) as (a & A0 & Ra & Cz).
 assert (Da:Z.of_nat d+1=a) by lia.
 split;[lia|]. split;[lia|]. split;[lia|].
 pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu.
 assert (Pz:Z.of_nat (upperP k)=8*lin3e83_law.pK k+16) by (unfold upperP,Pnx,PK,lin3e83_law.pK;lia).
 assert (Vb:(2^(16*Z.of_nat d) | 3*lin3e505_pay.exitPay k (2*d+1) (S d)+1192*4^Z.of_nat k+23)).
 { rewrite exit_val by lia. pose proof (value_two_adic k (2*d+1) (S d) K ltac:(lia) ltac:(lia)) as T. replace (2*d+1-S d)%nat with d in T by lia. exact T. }
 assert (Vc:(2^(16*Z.of_nat d) | 3*lin3e505_pay.exitPay k (2*d+2) (S d)+1192*4^Z.of_nat k+23)).
 { rewrite exit_val by lia. pose proof (value_two_adic k (2*d+2) (S d) K ltac:(lia) ltac:(lia)) as T. replace (2*d+2-S d)%nat with (S d) in T by lia.
   apply (Z.divide_trans _ (2^(16*Z.of_nat (S d))));[|exact T]. rewrite Nat2Z.inj_succ. replace (16*Z.succ (Z.of_nat d)) with (16*Z.of_nat d+16) by lia.
   rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. }
 assert (Vx:(2^(16*Z.of_nat d) | 4^Z.of_nat (upperP k))).
 { clear - Pz Ra Da A0. generalize dependent (Z.of_nat (upperP k)). intros z Pz. rewrite lin3xx0_root.pow4_two by lia. apply lin3ex5_tie.pow2_div. lia. }
 unfold restForm. fold d.
 set (b:=lin3e505_pay.exitPay k (2*d+1) (S d)) in *. set (c:=lin3e505_pay.exitPay k (2*d+2) (S d)) in *. set (X:=4^Z.of_nat (upperP k)) in *.
 replace (3*(1024*(X*X)-128*X*(lin3x05_guard.contact k-b)-32*X+b+4*c+9*Z.of_nat (upperP k)+14)+4304*4^Z.of_nat k+433)
  with (X*(3*(1024*X-128*(lin3x05_guard.contact k-b)-32))+(3*b+1192*4^Z.of_nat k+23)+4*(3*c+1192*4^Z.of_nat k+23)) by (clear - Pu;lia).
 apply Z.divide_add_r;[apply Z.divide_add_r|].
 - apply Z.divide_mul_l. exact Vx.
 - exact Vb.
 - apply Z.divide_mul_r. exact Vc.
Qed.
