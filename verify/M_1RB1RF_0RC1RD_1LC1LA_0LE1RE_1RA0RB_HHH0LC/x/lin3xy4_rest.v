(* lin3xy4_rest: draft *)
From Coq Require Import Arith ZArith NArith Lia Znumtheory.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e223_place lin3e671_law lin3e668_law lin3e557_fields lin3e9_inv lin3e9_unit lin3e27_merge lin3b1_jump.
From L3 Require lin3xy4_adic lin3xw8b_num lin3xw8_pick lin3xx1_num lin3xx0_contact lin3xx0_root lin3xw8_root lin3xv7_root lin3e573_order lin3e555_order lin3e257_measured lin3e504_hist lin3e259_index lin3e41_tow lin3e27_geo lin3e38_k2
 lin3e35_hcr lin3e83_law lin3e669_origin lin3e505_pay lin3e722_price lin3i24_root lin3e720_law lin3e507_seq lin3e271_full lin3e227_upper lin3e38_sz lin3e39_sz lin3e42_fast
 lin3xu2_core lin3xu2_fall lin3e775_law lin3e775_clock lin3e775_seed lin3e775_walk lin3e775_bill lin3e774_residue lin3e772_index lin3xu9_price lin3xu3_num lin3x05_guard lin3x05_one lin3ex5_tie lin3e17_law lin3e722_cap lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lam2 := lin3e27_geo.lam2.
Local Notation val k u j := (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u j).
From L3 Require Import lin3xx1_num.
Section Thin.
Variables (P:nat) (Kc h g1:Z).
Local Notation Nc := (Kc-18*Z.of_nat P-20).
Hypotheses (Kc0:0<Kc) (Hu:exists m,13<=m /\ Nc=3*m+1) (H0:0<=h) (HV:2*h<=2*Z.of_nat P+5)
 (Hd:(2^(2*h) | 3*g1+Kc)) (Hg:0<g1)
 (Hn:lin3xw8_pick.needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4)
 (Hs:12*lin3xw8b_num.thinF P+4*Kc+5000<2^(2*h)).
Local Notation D := (2^(2*h)).
Local Notation F := (lin3xw8b_num.thinF P).
Local Notation R := (3*g1+Kc).
Local Notation Q := (4^Z.of_nat (S (2*P+2))).
Lemma dQ : (D | Q).
Proof. rewrite Z.pow_mul_r by lia. change (2^2) with 4. replace (Z.of_nat (S (2*P+2))) with (h+(Z.of_nat (S (2*P+2))-h)) by ring. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. Qed.
Lemma need3 : 3*lin3xw8_pick.needR P=8*Q-8-18*Z.of_nat P-12.
Proof. rewrite Hn. pose proof (lp3 (2*P+2)). lia. Qed.
Lemma win_a : ~(g1<F).
Proof. intro L. pose proof (lin3xw8b_num.low_F P 0 ltac:(lia)) as (F0 & _). destruct Hu as (m & M & Em). pose proof (div_small D R ltac:(lia) Hd ltac:(lia)). lia. Qed.
Lemma win_b : ~(-F<lin3xw8_pick.needR P-g1<2*F).
Proof.
 intro B. pose proof need3 as N3. pose proof (lin3xw8b_num.low_F P 0 ltac:(lia)) as (F0 & _). destruct Hu as (m & M & Em).
 assert (Dv:(D | 8*Q-R)) by (apply Z.divide_sub_r;[apply Z.divide_mul_r,dQ|exact Hd]).
 pose proof (div_small D _ ltac:(lia) Dv ltac:(lia)). lia.
Qed.
Lemma win_c w : (w<=2*P+2)%nat ->
 ((w<=2*P+1)%nat /\ -13<lin3xw8_pick.eW P w (Z.to_N g1)<lin3xw8b_num.lowW w) \/ lin3xw8b_num.midW w (lin3xw8_pick.eW P w (Z.to_N g1)) -> False.
Proof.
 intros W Ws. pose proof need3 as N3. destruct (lin3xw8b_num.low_F P w W) as (F0 & Lw). destruct Hu as (m & M & Em).
 pose proof (lp3 w) as Lp. set (Y:=4^Z.of_nat (S w)) in *. destruct (four_mod3 (Z.of_nat (S w)) ltac:(lia)) as (y & Ey). fold Y in Ey.
 assert (Y0:0<Y) by (apply Z.pow_pos_nonneg;lia).
 assert (Ew:3*lin3xw8_pick.eW P w (Z.to_N g1)=R+8*Y-8*Q-Nc-8) by (unfold lin3xw8_pick.eW;rewrite Z2N.id by lia;lia).
 assert (Dz:(D | 3*lin3xw8_pick.eW P w (Z.to_N g1)-8*Y+Nc+8)).
 { replace (3*lin3xw8_pick.eW P w (Z.to_N g1)-8*Y+Nc+8) with (R-8*Q) by lia. apply Z.divide_sub_r;[exact Hd|apply Z.divide_mul_r,dQ]. }
 set (e:=lin3xw8_pick.eW P w (Z.to_N g1)) in *. unfold lin3xw8b_num.lowW,lin3xw8b_num.midW in *. fold e in Ws.
 destruct (tri h (Z.of_nat (S w)) H0 ltac:(lia)) as [T|[T|T]];fold Y in T.
 - assert (Dy:(D | 3*e+Nc+8)) by (replace (3*e+Nc+8) with ((3*e-8*Y+Nc+8)+8*Y) by ring;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,T]).
   destruct Ws as [(_ & A & B)|(A & B)].
   + pose proof (div_small D _ ltac:(lia) Dy ltac:(lia)). lia.
   + assert (Dy2:(D | 3*(e-Y+1)+Nc+5)) by (replace (3*(e-Y+1)+Nc+5) with ((3*e+Nc+8)-3*Y) by ring;apply Z.divide_sub_r;[exact Dy|apply Z.divide_mul_r,T]).
     pose proof (div_small D _ ltac:(lia) Dy2 ltac:(lia)). lia.
 - destruct Ws as [(_ & A & B)|(A & B)].
   + assert (Dy:(D | 3*e+Nc+8)) by (replace (3*e+Nc+8) with ((3*e-8*Y+Nc+8)+2*D) by lia;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,Z.divide_refl]).
     pose proof (div_small D _ ltac:(lia) Dy ltac:(lia)). lia.
   + assert (Dy:(D | 3*e+Nc+8)) by (replace (3*e+Nc+8) with ((3*e-8*Y+Nc+8)+2*D) by lia;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,Z.divide_refl]).
     assert (Dy2:(D | 3*(e-Y+1)+Nc+5+3*Y)) by (replace (3*(e-Y+1)+Nc+5+3*Y) with (3*e+Nc+8) by ring;exact Dy).
     pose proof (div_small D _ ltac:(lia) Dy2 ltac:(lia)). lia.
 - destruct Ws as [(_ & A & B)|(A & B)].
   + pose proof (div_small D _ ltac:(lia) Dz ltac:(lia)). lia.
   + pose proof (div_small D _ ltac:(lia) Dz ltac:(lia)). lia.
Qed.
Theorem thin7_none : ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof.
 unfold lin3xw8b_num.thin7. rewrite Z2N.id by lia. intros [A|[B|(w & _ & W & _ & Ws)]].
 - exact (win_a A).
 - exact (win_b B).
 - exact (win_c w W Ws).
Qed.
End Thin.
Lemma seek_neg p T v : T<0 -> lin3e775_clock.seek (S p) T v=(S p,T,v).
Proof. intro H. cbn [lin3e775_clock.seek]. destruct (Z.ltb_spec T 0);[reflexivity|lia]. Qed.
Lemma seek_any n T v : (1<=n)%nat -> T<0 -> lin3e775_clock.seek n T v=(n,T,v).
Proof. intros N H. destruct n as [|p];[lia|exact (seek_neg p T v H)]. Qed.
Local Notation scale := lin3e774_residue.scale.
Section Rest.
Variables (P:nat) (x b c:Z).
Hypotheses (RA:lin3e42_fast.RegA P) (M4:(P mod 4=0)%nat) (B0:0<=b) (C0:0<=c) (X0:0<=x).
Local Notation X := (4^Z.of_nat P).
Definition restForm : Z := 1024*(X*X)-128*X*(x-b)-32*X+b+4*c+9*Z.of_nat P+14.
Theorem rest_form : 24*X<12*Z.of_nat P+16+4*x -> 15*(12*Z.of_nat P+16+4*x)<=472*X ->
 (exists v,lin3xu2_core.cascade P 0 x=(nil,(P,P,lin3e775_seed.lowStart P x,v))) /\
 restForm=Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P x) /\ 0<restForm.
Proof.
 intros Lo Hi. pose proof (proj1 RA) as Rg. pose proof (proj1 (proj2 RA)) as Ch.
 assert (Ls:lin3e775_seed.lowStart P x<0) by (clear - Lo;unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt,scale;lia).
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
 assert (Fm:restForm=Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P x)).
 { unfold lin3e271_full.train_cost,gz.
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
 split;[|exact (conj Fm Pos)].
 unfold lin3xu2_core.cascade,lin3e775_law.priceSeek. rewrite (seek_any P _ _ ltac:(lia) Ls). cbn [lin3xu2_fall.later]. rewrite Nat.sub_diag,Nat.add_0_r. eexists. reflexivity.
Qed.
End Rest.
