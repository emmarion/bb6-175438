(* lin3yb1_rest3 (stage lin3yb1): THE FEE'S REST AT A ROOT OF REMAINDER 3 ON RUNG 0, IN PRICES ALONE.  X = 4^P, A = 12P+16+4x.
   rest_num  : lin3xx1_rest.rest_form with the fee train_cost P b c and any prices b, c, x (there the default root's): for 24 X < A, 15 A <= 472 X the rest is rf P b c x > 0;
   rest_line : on the line, b = lx k (4m+13), c = lx k (4m+14): 2^(16(2m+6)) divides 3 rf + 4304 4^k + 433 (lin3xx1_rest.rest_two_adic with lin3yb1_mnum.lx_two);
   no_thin   : so the rest is in none of the windows lin3xw8b_num.thin7 (lin3xx1_num.thin7_none).   No level, no step bound. *)
From Coq Require Import Arith ZArith NArith Lia Znumtheory.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e223_place lin3e9_inv lin3e9_unit lin3e27_merge lin3b1_jump.
From L3 Require lin3xx0_contact lin3xx0_root lin3xx1_num lin3xx1_rest lin3xx1_cover lin3xw8_pick lin3xw8b_num lin3e35_hcr lin3e83_law lin3e271_full lin3e722_price lin3e227_upper lin3e38_sz lin3e39_sz lin3e42_fast lin3e38_lvl lin3yb1_mnum
 lin3xu2_core lin3xu2_fall lin3e775_law lin3e775_clock lin3e775_seed lin3e775_walk lin3e775_bill lin3e774_residue lin3e772_index lin3xu9_price lin3xu3_num lin3ex5_tie lin3e17_law lin3e722_cap lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation scale := lin3e774_residue.scale.
Definition rf (P:nat) (b c x:Z) : Z := let X:=4^Z.of_nat P in 1024*(X*X)-128*X*(x-b)-32*X+b+4*c+9*Z.of_nat P+14.
Theorem rest_num P b c x : lin3e42_fast.RegA P -> lin3e38_sz.RegSz P -> lin3e39_sz.ChSz P -> 0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P -> 0<=x -> 24*4^Z.of_nat P<12*Z.of_nat P+16+4*x -> 15*(12*Z.of_nat P+16+4*x)<=472*4^Z.of_nat P ->
 Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P x)=rf P b c x /\ 0<rf P b c x.
Proof.
 intros RA Rg Ch B0 B1 C0 C1 X0 Lo Hi. set (X:=4^Z.of_nat P) in *.
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.UK_R P Rg) as UE. pose proof (lin3e38_sz.Cw_R P Rg) as CwE.
 pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e39_sz.OGPE_R P Rg) as OP.
 pose proof (lin3xu3_num.need_form P Rg Ch) as Nd. pose proof (lin3e722_cap.og_full P RA) as OG. cbv zeta in OG.
 pose proof (proj1 Rg) as Big.
 assert (Xp:0<X) by (apply Z.pow_pos_nonneg;lia).
 assert (Sc:scale P=X) by reflexivity.
 assert (S1:scale (S P)=4*X) by (unfold scale,X;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
 assert (E2:16*4^Z.of_nat (P+P-2)=X*X) by (unfold X;replace (Z.of_nat (P+P-2)) with (Z.of_nat P+Z.of_nat P-2) by lia;rewrite <-Z.pow_add_r by lia;
   replace (Z.of_nat P+Z.of_nat P) with (2+(Z.of_nat P+Z.of_nat P-2)) at 2 by ring;rewrite Z.pow_add_r by lia;reflexivity).
 assert (E3:4*4^Z.of_nat (2*S P-3)=X*X) by (unfold X;replace (Z.of_nat (2*S P-3)) with (Z.of_nat P+Z.of_nat P-1) by lia;rewrite <-Z.pow_add_r by lia;
   replace (Z.of_nat P+Z.of_nat P) with (1+(Z.of_nat P+Z.of_nat P-1)) at 2 by ring;rewrite Z.pow_add_r by lia;reflexivity).
 destruct (lin3xu9_price.cost_sum P P (lin3e775_seed.lowStart P x) ltac:(lia)) as (_ & _ & _ & Cs).
 replace (P+P+2)%nat with (2*P+2)%nat in Cs by lia.
 assert (X5:1000<=X) by (pose proof (Z.pow_le_mono_r 4 5 (Z.of_nat P) ltac:(lia) ltac:(lia));unfold X;lia).
 assert (XX:1000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 split.
 { unfold lin3e271_full.train_cost,gz. fold X.
   assert (G0:0<=(128*X+1)*b+OGc (S P) (KR P) true) by (assert (0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;lia);assert (0<=X*X) by (apply Z.mul_nonneg_nonneg;lia);lia). rewrite (Z2N.id _ G0).
   unfold lin3e775_walk.shortCost,lin3e775_walk.shortE in *. unfold lin3e775_bill.evenValue,lin3e775_bill.afterValue in *.
   unfold PEc in OP. rewrite CwE,KE in OP. replace (S P-1)%nat with P in OP by lia.
   unfold lin3e227_upper.tollL. rewrite UE,KE. cbn [hdd Z.of_nat] in *. rewrite KE in G0,OG.
   assert (XL:3*(X*Z.of_N (LpN P))=4*(X*X)-X) by (replace (3*(X*Z.of_N (LpN P))) with (X*(3*Z.of_N (LpN P))) by ring;rewrite LA;unfold X;ring).
   assert (L2:3*Z.of_N (LpN (2*P+2))=64*(X*X)-1).
   { pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E. replace (Z.of_nat (S (2*P+2))) with (3+(Z.of_nat P+Z.of_nat P)) in E by lia.
     rewrite !Z.pow_add_r in E by lia. change (4^3) with 64 in E. fold X in E. lia. }
   assert (B0':0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;lia).
   rewrite Z2N.id by lia. rewrite S1 in *. rewrite Sc in Nd. unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt,scale in *. fold X in OP,Cs,Nd,LA|-*.
   unfold rf. cbv zeta. fold X. clear - OP Cs E2 E3 XL L2 Nd LA. lia. }
 assert (Xb:0<=X*b) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Xx:X*(60*x)<=X*(472*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 unfold rf. cbv zeta. fold X. clear - XX Xb Xx B0 C0 X0. lia.
Qed.
Section Line.
Variables (k m:nat).
Hypothesis K : (7<=k)%nat.
Hypothesis Rm : 16*Z.of_nat (2*m+7)+18<=lin3e83_law.pK k.
Hypothesis Dm : 20*Z.of_nat k+999<=Z.of_nat (2*m+6).
Local Notation P := (upperP k).
Local Notation b := (lin3yb1_mnum.lx k (4*m+13)).
Local Notation c := (lin3yb1_mnum.lx k (4*m+14)).
Theorem rest_line x : (2^(16*Z.of_nat (2*m+6)) | 3*rf P b c x+4304*4^Z.of_nat k+433).
Proof.
 pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu.
 assert (Pz:Z.of_nat (upperP k)=8*lin3e83_law.pK k+16) by (unfold upperP,Pnx,PK,lin3e83_law.pK;lia).
 assert (H1:((4*m+13)/2=2*m+6)%nat) by (symmetry;apply (Nat.div_unique _ 2 _ 1);lia). assert (H2:((4*m+14)/2=2*m+7)%nat) by (symmetry;apply (Nat.div_unique _ 2 _ 0);lia).
 pose proof (lin3yb1_mnum.lx_two k (4*m+13) K ltac:(lia) ltac:(rewrite H1;lia)) as Vb. rewrite H1 in Vb.
 pose proof (lin3yb1_mnum.lx_two k (4*m+14) K ltac:(lia) ltac:(rewrite H2;exact Rm)) as Vc. rewrite H2 in Vc.
 set (d:=Z.of_nat (2*m+6)) in *. replace (Z.of_nat (2*m+7)) with (d+1) in Vc by lia.
 assert (Vc':(2^(16*d) | 3*c+1192*4^Z.of_nat k+23)).
 { apply (Z.divide_trans _ (2^(16*(d+1))));[|exact Vc]. replace (16*(d+1)) with (16*d+16) by lia. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. }
 assert (Vx:(2^(16*d) | 4^Z.of_nat (upperP k))).
 { clear - Pz Rm Dm. generalize dependent (Z.of_nat (upperP k)). intros z Pz. rewrite lin3xx0_root.pow4_two by lia. apply lin3ex5_tie.pow2_div. lia. }
 unfold rf. cbv zeta. set (X:=4^Z.of_nat (upperP k)) in *. generalize dependent b. generalize dependent c. intros c1 _ Vc' b1 Vb.
 replace (3*(1024*(X*X)-128*X*(x-b1)-32*X+b1+4*c1+9*Z.of_nat (upperP k)+14)+4304*4^Z.of_nat k+433)
  with (X*(3*(1024*X-128*(x-b1)-32))+(3*b1+1192*4^Z.of_nat k+23)+4*(3*c1+1192*4^Z.of_nat k+23)) by (clear - Pu;lia).
 apply Z.divide_add_r;[apply Z.divide_add_r|].
 - apply Z.divide_mul_l. exact Vx.
 - exact Vb.
 - apply Z.divide_mul_r. exact Vc'.
Qed.
Lemma need_two : lin3xw8_pick.needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4.
Proof.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & Ch & _). change (lin3e38_lvl.PL k 1) with (upperP k) in Rg,Ch.
 pose proof (lin3xu3_num.need_form (upperP k) Rg Ch) as N. pose proof (lin3e35_hcr.pow4_L (2*upperP k+2)) as E.
 replace (Z.of_nat (S (2*upperP k+2))) with (3+(Z.of_nat (upperP k)+Z.of_nat (upperP k))) in E by lia. rewrite !Z.pow_add_r in E by lia. change (4^3) with 64 in E.
 unfold lin3xw8_pick.needR. unfold lin3e774_residue.scale in N. lia.
Qed.
Theorem no_thin x : 0<rf P b c x -> ~lin3xw8b_num.thin7 P (Z.to_N (rf P b c x)).
Proof.
 intro Pos. assert (Pz:Z.of_nat (upperP k)=8*lin3e83_law.pK k+16) by (unfold upperP,Pnx,PK,lin3e83_law.pK;lia).
 exact (lin3xx1_num.thin7_none P (4^Z.of_nat k) (8*Z.of_nat (2*m+6)) (rf P b c x) (lin3xx0_contact.upper_u k ltac:(lia)) (lin3xx1_cover.u_mod3 k)
   ltac:(lia) ltac:(lia) ltac:(replace (2*(8*Z.of_nat (2*m+6))) with (16*Z.of_nat (2*m+6)) by ring;exact (rest_line x)) Pos need_two (lin3xx1_cover.size_ok k _ K Dm)).
Qed.
End Line.
