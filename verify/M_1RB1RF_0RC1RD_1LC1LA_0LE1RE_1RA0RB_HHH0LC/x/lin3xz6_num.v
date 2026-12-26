(* lin3xz6_num (stage lin3xz6; from lin3xw8b_num and lin3xy4_rest by work/lin3xz6/gen1.py): THE K1 LADDER AT THE COLLISION CELL.
     A row entered on the front F1 reads its word behind K1, which needs needG P = 8 L_(2P+1) - 6P - 4 (behind KE: needR P = 8 L_(2P+2) - 6P - 4); the rungs are w <= 2P + 1.
     need_G     : needG from needR;   pickG : thinG, or the rest holds the word with thinF P to spare, or some rung of the K1 ladder takes it;
     thinG_none : thinG holds no rest g1 with 2^(2h) | 3 g1 + Kc, Kc = 18 P + 21 modulo 3 (lin3xy4_rest.thin7_none, the same argument).  Row-free: P alone.  No cap, no test. *)
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e93_sweep lin3e105_skel lin3v07_zero lin3e20_zone.
From L3 Require lin3e111_conv lin3e111_marg lin3w58_life lin3e93_frz lin3xw2_fold lin3xw8_fold lin3xv7_num lin3xu3_num lin3e123_tg lin3x11_debris lin3k_phi lin3e35_kap lin3e714_train lin3e707_cost lin3e35_hcr.
From L3 Require Import lin3xw8_pick.
From L3 Require lin3w58_band lin3e35_kap lin3e35_hcr lin3xy4_rest lin3xx1_num lin3xw8_kfold lin3xs8_ladfold lin3e126_foldz lin3e51_wakef lin3e98_frz0 lin3e0_fastphi.
From L3 Require Import lin3xw8b_num.
From Coq Require Import Znumtheory.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Definition needG P : Z := Z.of_N (lin3e126_foldz.bneedG (2*P+2)).
Definition eG P w g1 : Z := Z.of_N g1+8*Z.of_N (LpN w)-needG P.
Lemma need_G P : (512<=P)%nat -> needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4 -> needG P=8*Z.of_N (LpN (2*P+1))-6*Z.of_nat P-4.
Proof.
 intros L N. unfold needG. unfold needR in N. set (p:=(2*P+2)%nat) in *. pose proof (lin3e98_frz0.frz_room0 p) as F0. rewrite <-lin3e51_wakef.fzcl_eq in F0.
 assert (EN:Z.of_N (bnE p)=(8*Z.of_N (LpN p)+4*Z.of_nat p+12-Z.of_nat (lin3e51_wakef.fzcl p))%Z) by (unfold bnE;rewrite lin3b1_jump.LpN_eq;lia).
 assert (EG:Z.of_N (lin3e126_foldz.bneedG p)=(8*Z.of_N (LpN (p-1))+4*Z.of_nat p+12-Z.of_nat (lin3e51_wakef.fzcl p))%Z).
 { destruct (lin3w58_band.fzcl_m4 p ltac:(unfold p;lia)) as (z & Fz & Fl). pose proof (lin3e35_kap.LpN_lin (p-1)) as D1. pose proof (lin3e35_hcr.pow4_L (p-1)) as E1.
   assert (Pw:(1000*Z.of_nat p<=4^Z.of_nat (S (p-1)))%Z).
   { replace (Z.of_nat (S (p-1))) with (8+(Z.of_nat p-8))%Z by (unfold p;lia). rewrite Z.pow_add_r by (unfold p;lia). change (4^8)%Z with 65536%Z. pose proof (Z.pow_gt_lin_r 4 (Z.of_nat p-8) ltac:(lia) ltac:(unfold p;lia)). lia. }
   unfold lin3e126_foldz.bneedG. rewrite lin3e0_fastphi.LpF_eq. lia. }
 replace (p-1)%nat with (2*P+1)%nat in EG by (unfold p;lia). lia.
Qed.
Lemma eG_down P w g1 : eG P w g1=eG P (S w) g1-6*Z.of_N (LpN (S w))-2.
Proof. unfold eG. rewrite LpN_S. lia. Qed.
Definition thinG P (g1:N) : Prop :=
 let d:=needG P-Z.of_N g1 in
 Z.of_N g1<thinF P \/ (-thinF P<d<2*thinF P) \/
 exists w,thinF P<=6*Z.of_N (LpN w) /\ (w<=2*P+1)%nat /\ eG P w g1<=6*Z.of_N (LpN w)-11 /\
  (((w<=2*P)%nat /\ -13<eG P w g1<lowW w) \/ midW w (eG P w g1)).
Definition goodG P w g1 : Prop := lowW w<=eG P w g1<=6*Z.of_N (LpN w)-11 /\ ~midW w (eG P w g1) /\ (w=(2*P+1)%nat -> thinF P<=eG P w g1).
Lemma rungG P w g1 : (2<=w<=2*P+1)%nat -> goodG P w g1 -> eG P w g1 mod 2=1 ->
 lin3xw8_kfold.k1B (2*P+2) w g1=true /\ Z.of_N (lin3xs8_ladfold.ladE (2*P+2) w g1)=eG P w g1.
Proof.
 intros W ((E0 & E1) & Mid & _) Od. pose proof (LpN_eq w) as Ew. pose proof (polyL_low w) as Pl. unfold midW in Mid.
 assert (L0:0<=lowW w) by (unfold lowW;nia).
 assert (Ke:Z.of_N (lin3xs8_ladfold.ladE (2*P+2) w g1)=eG P w g1) by (unfold lin3xs8_ladfold.ladE,eG,needG in *;lia).
 split;[|exact Ke]. unfold lin3xw8_kfold.k1B. cbv zeta.
 repeat rewrite andb_true_iff. rewrite orb_true_iff, andb_true_iff. rewrite !Nat.leb_le, !N.leb_le, N.eqb_eq.
 assert (Md:(lin3xs8_ladfold.ladE (2*P+2) w g1 mod 2=1)%N) by (apply N2Z.inj;rewrite N2Z.inj_mod;rewrite Ke;exact Od).
 split;[|exact Md]. split;[split;[split;[lia|unfold eG,needG in *;lia]|lia]|lia].
Qed.
Lemma descendG P g1 w0 : needG P=8*Z.of_N (LpN (2*P+1))-6*Z.of_nat P-4 -> (2<=w0)%nat -> 2*Z.of_N (LpN w0)+11<=needG P-Z.of_N g1 -> thinF P<=Z.of_N g1 ->
 forall i,(w0+i<=2*P+1)%nat -> (-13<eG P (w0+i) g1 \/ (w0+i=2*P+1)%nat) ->
 (exists w,(w0<=w<=2*P+1)%nat /\ eG P w g1<=6*Z.of_N (LpN w)-11 /\ (((w<=2*P)%nat /\ -13<eG P w g1<lowW w) \/ midW w (eG P w g1))) \/ (exists w,(w0<=w<=2*P+1)%nat /\ goodG P w g1).
Proof.
 intros Nd W2 D1 G. induction i as [|i IH];intros Wi Hi.
 all:match goal with _:_ \/ (?a=_)%nat |- _ => set (w:=a) in * end.
 all:assert (Top:w=(2*P+1)%nat -> thinF P<=eG P w g1) by (intro Ew;unfold eG;rewrite Ew,Nd;lia).
 all:assert (Stop:eG P w g1<=6*Z.of_N (LpN w)-11 ->
   (exists w,(w0<=w<=2*P+1)%nat /\ eG P w g1<=6*Z.of_N (LpN w)-11 /\ (((w<=2*P)%nat /\ -13<eG P w g1<lowW w) \/ midW w (eG P w g1))) \/ (exists w,(w0<=w<=2*P+1)%nat /\ goodG P w g1)).
 1,3:intro E;destruct (Z_lt_ge_dec (eG P w g1) (lowW w)) as [B|B].
 1,3:left;exists w;(split;[unfold w in *;lia|split;[exact E|left]]);destruct Hi as [Hi|Hi];[|exfalso;destruct (low_F P w ltac:(lia)) as (_ & LF);specialize (Top Hi);lia];
   (split;[|lia]);destruct (Nat.eq_dec w (2*P+1)) as [Ew|Ew];[exfalso;destruct (low_F P w ltac:(lia)) as (_ & LF);specialize (Top Ew);lia|lia].
 1,2:destruct (Z_lt_ge_dec (3*Z.of_N (LpN w)-12) (eG P w g1)) as [M1|M1];[destruct (Z_lt_ge_dec (eG P w g1) (3*Z.of_N (LpN w)+5*Z.of_nat w)) as [M2|M2]|].
 1,4:left;exists w;(split;[unfold w in *;lia|split;[exact E|right;unfold midW;lia]]).
 1-4:right;exists w;(split;[unfold w in *;lia|split;[lia|split;[unfold midW;lia|exact Top]]]).
 - apply Stop. unfold w in *. rewrite Nat.add_0_r in *. unfold eG. lia.
 - destruct (Z_le_gt_dec (eG P w g1) (6*Z.of_N (LpN w)-11)) as [E|E];[exact (Stop E)|].
   apply IH;[lia|left]. assert (Ew:w=S (w0+i)) by (unfold w;lia). rewrite Ew in E. rewrite (eG_down P (w0+i) g1). lia.
Qed.
Definition roomG P (g1:N) (r:nat) : Prop := (lin3e126_foldz.bneedG (2*P+2)<=g1)%N /\ rN (g1-lin3e126_foldz.bneedG (2*P+2))=r /\ thinF P<=Z.of_N (g1-lin3e126_foldz.bneedG (2*P+2))<=64*p4 (Pnx P).
Definition rungG_takes P (g1:N) : Prop := exists w,thinF P<=6*Z.of_N (LpN w) /\ lin3xw8_kfold.k1B (2*P+2) w g1=true /\ (w=(2*P+1)%nat -> thinF P<=Z.of_N (lin3xs8_ladfold.ladE (2*P+2) w g1)).
Theorem pickG P g1 : (512<=P)%nat -> needG P=8*Z.of_N (LpN (2*P+1))-6*Z.of_nat P-4 ->
 ((0<Z.of_N g1)%Z -> (Z.of_N g1-needG P) mod 4=1) -> Z.of_N g1<=64*p4 (Pnx P) ->
 thinG P g1 \/ roomG P g1 1 \/ rungG_takes P g1.
Proof.
 intros L Nd Res Up. destruct (low_F P 0 ltac:(lia)) as (K & _).
 destruct (Z_lt_ge_dec (Z.of_N g1) (thinF P)) as [G|G];[left;left;exact G|]. specialize (Res ltac:(lia)).
 destruct (Z_le_gt_dec (needG P-Z.of_N g1) (-thinF P)) as [D|D].
 - right. left. assert (Le:(lin3e126_foldz.bneedG (2*P+2)<=g1)%N) by (unfold needG in *;lia).
   split;[exact Le|]. split.
   + apply (lin3xu3_num.rN_of _ 1 ltac:(lia)). rewrite N2Z.inj_sub by exact Le. unfold needG in Res. exact Res.
   + rewrite N2Z.inj_sub by exact Le. unfold needG in *. pose proof (N2Z.is_nonneg (lin3e126_foldz.bneedG (2*P+2))). lia.
 - destruct (Z_lt_ge_dec (needG P-Z.of_N g1) (2*thinF P)) as [D1|D1];[left;right;left;lia|].
   destruct (low_rung P L) as (w0 & (W2 & Wh) & F0 & L0).
   assert (Wp:(w0<=2*P+1)%nat) by (pose proof (Nat.div_mod P 2 ltac:(lia));lia).
   destruct (descendG P g1 w0 Nd W2 ltac:(lia) ltac:(lia) (2*P+1-w0) ltac:(lia) ltac:(right;lia)) as [(w & W & E & B)|(w & W & Gd)].
   + left. right. right. exists w. pose proof (lp_mono w0 w ltac:(lia)) as Mo. split;[lia|]. split;[lia|]. split;[exact E|exact B].
   + right. right. pose proof (lp_mono w0 w ltac:(lia)) as Mo.
     assert (Od:eG P w g1 mod 2=1).
     { unfold eG. pose proof (Z.div_mod (Z.of_N g1-needG P) 4 ltac:(lia)) as Dz. rewrite Res in Dz.
       replace (Z.of_N g1+8*Z.of_N (LpN w)-needG P) with (1+(2*((Z.of_N g1-needG P)/4)+4*Z.of_N (LpN w))*2) by lia.
       rewrite Z.mod_add by lia. reflexivity. }
     destruct (rungG P w g1 ltac:(lia) Gd Od) as (CB & Ke). exists w. split;[lia|]. split;[exact CB|]. rewrite Ke. exact (proj2 (proj2 Gd)).
Qed.
From L3 Require Import lin3xx1_num.
Section Thin.
Variables (P:nat) (Kc h g1:Z).
Local Notation Nc := (Kc-18*Z.of_nat P-20).
Hypotheses (Kc0:0<Kc) (Hu:exists m,13<=m /\ Nc=3*m+1) (H0:0<=h) (HV:2*h<=2*Z.of_nat P+5)
 (Hd:(2^(2*h) | 3*g1+Kc)) (Hg:0<g1)
 (Hn:needG P=8*Z.of_N (LpN (2*P+1))-6*Z.of_nat P-4)
 (Hs:12*thinF P+4*Kc+5000<2^(2*h)).
Local Notation D := (2^(2*h)).
Local Notation F := (thinF P).
Local Notation R := (3*g1+Kc).
Local Notation Q := (4^Z.of_nat (S (2*P+1))).
Lemma dQ : (D | Q).
Proof. rewrite Z.pow_mul_r by lia. change (2^2) with 4. replace (Z.of_nat (S (2*P+1))) with (h+(Z.of_nat (S (2*P+1))-h)) by ring. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. Qed.
Lemma need3 : 3*needG P=8*Q-8-18*Z.of_nat P-12.
Proof. rewrite Hn. pose proof (lp3 (2*P+1)). lia. Qed.
Lemma win_a : ~(g1<F).
Proof. intro L. pose proof (low_F P 0 ltac:(lia)) as (F0 & _). destruct Hu as (m & M & Em). pose proof (div_small D R ltac:(lia) Hd ltac:(lia)). lia. Qed.
Lemma win_b : ~(-F<needG P-g1<2*F).
Proof.
 intro B. pose proof need3 as N3. pose proof (low_F P 0 ltac:(lia)) as (F0 & _). destruct Hu as (m & M & Em).
 assert (Dv:(D | 8*Q-R)) by (apply Z.divide_sub_r;[apply Z.divide_mul_r,dQ|exact Hd]).
 pose proof (div_small D _ ltac:(lia) Dv ltac:(lia)). lia.
Qed.
Lemma win_c w : (w<=2*P+1)%nat ->
 ((w<=2*P)%nat /\ -13<eG P w (Z.to_N g1)<lowW w) \/ midW w (eG P w (Z.to_N g1)) -> False.
Proof.
 intros W Ws. pose proof need3 as N3. destruct (low_F P w ltac:(lia)) as (F0 & Lw). destruct Hu as (m & M & Em).
 pose proof (lp3 w) as Lp. set (Y:=4^Z.of_nat (S w)) in *. destruct (four_mod3 (Z.of_nat (S w)) ltac:(lia)) as (y & Ey). fold Y in Ey.
 assert (Y0:0<Y) by (apply Z.pow_pos_nonneg;lia).
 assert (Ew:3*eG P w (Z.to_N g1)=R+8*Y-8*Q-Nc-8) by (unfold eG;rewrite Z2N.id by lia;lia).
 assert (Dz:(D | 3*eG P w (Z.to_N g1)-8*Y+Nc+8)).
 { replace (3*eG P w (Z.to_N g1)-8*Y+Nc+8) with (R-8*Q) by lia. apply Z.divide_sub_r;[exact Hd|apply Z.divide_mul_r,dQ]. }
 set (e:=eG P w (Z.to_N g1)) in *. unfold lowW,midW in *. fold e in Ws.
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
Theorem thinG_none : ~thinG P (Z.to_N g1).
Proof.
 unfold thinG. rewrite Z2N.id by lia. intros [A|[B|(w & _ & W & _ & Ws)]].
 - exact (win_a A).
 - exact (win_b B).
 - exact (win_c w W Ws).
Qed.
End Thin.
