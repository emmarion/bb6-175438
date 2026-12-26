(* lin3xw8_pick (lin3xw8, 2026-12-25): WHICH RUNG OF THE KE LADDER TAKES A REST g1, pure arithmetic, no machine.
   needR P = need of the word of size p = 2P + 2; d = needR P - g1 the missing room; eW P w g1 = g1 + 8 L_w - needR P (= e_w of the cell law).
   thinRest P g1: the explicit thin set, with E0 = 4^(P/2):
     (a) -4^P < d <= 0                     the rest holds the word with less than X to spare;
     (b) 0 < d < 2 L_(P/2) + 11            the word misses so little that the small register would live below level P/2;
     (c) some w in [P/2, 2P+2] with e_w <= 6 L_w - 11 and either e_w < E0 (and e_w > -13, or w = 2P+2), or 3 L_w - 12 < e_w < 3 L_w + 5 w.
   pick: (constructive) thinRest, or else if the rest has the residue of the root (g1 - need = 1 mod 4 when g1 > 0), either the rest holds the word with X to spare
   (lin3xv7_num.roomAt) or some rung w >= P/2 takes it (kwB, e_w >= E0).  Window (c) for one w has width < E0 + 13 or 5 w + 12 in g1.  PROVED. *)
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e93_sweep lin3e105_skel lin3v07_zero lin3e20_zone.
From L3 Require lin3e111_conv lin3w58_life lin3e93_frz lin3xw2_fold lin3xw8_fold lin3xv7_num lin3xu3_num lin3e123_tg lin3x11_debris lin3k_phi lin3e35_kap.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Definition needR P : Z := Z.of_N (bnE (2*P+2)).
Definition eW P w g1 : Z := Z.of_N g1+8*Z.of_N (LpN w)-needR P.
Definition thinRest P (g1:N) : Prop :=
 let d:=needR P-Z.of_N g1 in
 (-p4 P<d<=0) \/ (0<d<2*Z.of_N (LpN (P/2))+11) \/
 exists w,(P/2<=w<=2*P+2)%nat /\ eW P w g1<=6*Z.of_N (LpN w)-11 /\
  (((-13<eW P w g1 \/ w=(2*P+2)%nat) /\ eW P w g1<p4 (P/2)) \/ (3*Z.of_N (LpN w)-12<eW P w g1<3*Z.of_N (LpN w)+5*Z.of_nat w)).
Lemma half_big P : (512<=P)%nat -> 1000*(Z.of_nat P*Z.of_nat P)<=p4 (P/2).
Proof.
 intro L. set (m:=(P/2)%nat). assert (Hm:(256<=m)%nat /\ (P<=2*m+1)%nat) by (unfold m;pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia).
 pose proof (lin3e123_tg.pow4_grow m ltac:(lia)) as G. change (2^43) with 8796093022208 in G.
 assert (A:(Z.of_nat m+2)*(Z.of_nat m+2)<=(Z.of_nat m+2)^4).
 { replace ((Z.of_nat m+2)^4) with (((Z.of_nat m+2)*(Z.of_nat m+2))*((Z.of_nat m+2)*(Z.of_nat m+2))) by ring.
   rewrite <-(Z.mul_1_r ((Z.of_nat m+2)*(Z.of_nat m+2))) at 1. apply Z.mul_le_mono_nonneg_l;nia. }
 assert (B:Z.of_nat P*Z.of_nat P<=4*((Z.of_nat m+2)*(Z.of_nat m+2))) by nia. lia.
Qed.
Lemma lp_mono a b : (a<=b)%nat -> Z.of_N (LpN a)<=Z.of_N (LpN b).
Proof. intro H. pose proof (lin3xu9_mark.label_mono a b H). lia. Qed.
Lemma eW_down P w g1 : eW P w g1=eW P (S w) g1-6*Z.of_N (LpN (S w))-2.
Proof. unfold eW. rewrite LpN_S. lia. Qed.
Lemma kwB_of P w g1 : (512<=P)%nat -> (P/2<=w<=2*P+2)%nat -> p4 (P/2)<=eW P w g1<=6*Z.of_N (LpN w)-11 ->
 ~(3*Z.of_N (LpN w)-12<eW P w g1<3*Z.of_N (LpN w)+5*Z.of_nat w) -> eW P w g1 mod 2=1 ->
 lin3xw8_fold.kwB (2*P+2) w g1=true /\ p4 (P/2)<=Z.of_N (lin3xw2_fold.keE (2*P+2) w g1).
Proof.
 intros L W (E0 & E1) Mid Od. pose proof (half_big P L) as H. pose proof (lin3e111_conv.p4_pos (P/2)) as Pp. pose proof (Nat.div_mod P 2 ltac:(lia)) as Dv. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as Dm. pose proof (LpN_eq w) as Ew.
 assert (Ke:Z.of_N (lin3xw2_fold.keE (2*P+2) w g1)=eW P w g1) by (unfold lin3xw2_fold.keE,eW,needR in *;lia).
 assert (Pl:Z.of_nat (lin3w58_life.polyL w+12*w)<=300*(Z.of_nat P*Z.of_nat P)).
 { assert (Bn:(lin3w58_life.polyL w+12*w<=32*(w*w)+64*w+60)%nat) by (unfold lin3w58_life.polyL,lin3e93_frz.mf;nia).
   assert (W2:(w*w<=(2*P+2)*(2*P+2))%nat) by (apply Nat.mul_le_mono;lia).
   assert (W3:(w*w<=4*(P*P)+8*P+4)%nat) by (replace (4*(P*P)+8*P+4)%nat with ((2*P+2)*(2*P+2))%nat by ring;exact W2).
   assert (PP:(512*P<=P*P)%nat) by (apply Nat.mul_le_mono_r;lia).
   assert (Bz:(32*(w*w)+64*w+60<=300*(P*P))%nat) by lia. rewrite <-Nat2Z.inj_mul. lia. }
 split;[|lia]. unfold lin3xw8_fold.kwB. cbv zeta.
 repeat rewrite andb_true_iff. rewrite orb_true_iff, andb_true_iff. rewrite !Nat.leb_le, !N.leb_le, N.eqb_eq.
 assert (Md:(lin3xw2_fold.keE (2*P+2) w g1 mod 2=1)%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod. rewrite Ke. exact Od. }
 split;[|exact Md]. split;[split;[split;[lia|unfold eW,needR in *;lia]|lia]|lia].
Qed.
Definition badW P w g1 : Prop := ((-13<eW P w g1 \/ w=(2*P+2)%nat) /\ eW P w g1<p4 (P/2)) \/ (3*Z.of_N (LpN w)-12<eW P w g1<3*Z.of_N (LpN w)+5*Z.of_nat w).
Definition goodW P w g1 : Prop := p4 (P/2)<=eW P w g1<=6*Z.of_N (LpN w)-11 /\ ~(3*Z.of_N (LpN w)-12<eW P w g1<3*Z.of_N (LpN w)+5*Z.of_nat w).
Lemma descend P g1 w0 : (2<=w0)%nat -> 2*Z.of_N (LpN w0)+11<=needR P-Z.of_N g1 ->
 forall i,(w0+i<=2*P+2)%nat -> (-13<eW P (w0+i) g1 \/ (w0+i=2*P+2)%nat) ->
 (exists w,(w0<=w<=2*P+2)%nat /\ eW P w g1<=6*Z.of_N (LpN w)-11 /\ badW P w g1) \/ (exists w,(w0<=w<=2*P+2)%nat /\ goodW P w g1).
Proof.
 intros W2 D1. induction i as [|i IH];intros Wi Hi.
 - rewrite Nat.add_0_r in *. assert (E:eW P w0 g1<=6*Z.of_N (LpN w0)-11) by (unfold eW in *;lia).
   destruct (Z_lt_ge_dec (eW P w0 g1) (p4 (P/2))) as [B|B];[left;exists w0;split;[lia|split;[exact E|left;split;[exact Hi|exact B]]]|].
   destruct (Z_lt_ge_dec (3*Z.of_N (LpN w0)-12) (eW P w0 g1)) as [M1|M1];[destruct (Z_lt_ge_dec (eW P w0 g1) (3*Z.of_N (LpN w0)+5*Z.of_nat w0)) as [M2|M2]|].
   + left. exists w0. split;[lia|split;[exact E|right;lia]].
   + right. exists w0. split;[lia|]. split;[lia|lia].
   + right. exists w0. split;[lia|]. split;[lia|lia].
 - set (w:=(w0+S i)%nat) in *. destruct (Z_le_gt_dec (eW P w g1) (6*Z.of_N (LpN w)-11)) as [E|E].
   + destruct (Z_lt_ge_dec (eW P w g1) (p4 (P/2))) as [B|B];[left;exists w;split;[lia|split;[exact E|left;split;[exact Hi|exact B]]]|].
     destruct (Z_lt_ge_dec (3*Z.of_N (LpN w)-12) (eW P w g1)) as [M1|M1];[destruct (Z_lt_ge_dec (eW P w g1) (3*Z.of_N (LpN w)+5*Z.of_nat w)) as [M2|M2]|].
     * left. exists w. split;[lia|split;[exact E|right;lia]].
     * right. exists w. split;[lia|]. split;[lia|lia].
     * right. exists w. split;[lia|]. split;[lia|lia].
   + apply IH;[lia|left]. assert (Ew:w=S (w0+i)) by (unfold w;lia). rewrite Ew in E. rewrite (eW_down P (w0+i) g1). lia.
Qed.
Theorem pick P g1 : (512<=P)%nat -> needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4 ->
 ((0<Z.of_N g1)%Z -> (Z.of_N g1-needR P) mod 4=1) -> Z.of_N g1<=64*p4 (Pnx P) ->
 thinRest P g1 \/ lin3xv7_num.roomAt P (2*P+2) g1 1 \/ exists w,(P/2<=w)%nat /\ lin3xw8_fold.kwB (2*P+2) w g1=true /\ p4 (P/2)<=Z.of_N (lin3xw2_fold.keE (2*P+2) w g1).
Proof.
 intros L Nd Res Up. pose proof (half_big P L) as H. pose proof (lin3x11_debris.p4_mono (P/2) P ltac:(apply Nat.Div0.div_le_upper_bound;lia)) as Mh.
 pose proof (Nat.div_mod P 2 ltac:(lia)) as Dv. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as Dm.
 destruct (Z_le_gt_dec (needR P-Z.of_N g1) (-p4 P)) as [D|D].
 - right. left. assert (Pp:0<p4 P) by (pose proof (lin3e111_conv.p4_pos P);lia).
   assert (Le:(bnE (2*P+2)<=g1)%N) by (unfold needR in *;lia).
   split;[exact Le|]. split.
   + apply (lin3xu3_num.rN_of _ 1 ltac:(lia)). rewrite N2Z.inj_sub by exact Le. specialize (Res ltac:(unfold needR in *;lia)). unfold needR in Res. exact Res.
   + rewrite N2Z.inj_sub by exact Le. unfold needR in *. pose proof (N2Z.is_nonneg (bnE (2*P+2))). lia.
 - destruct (Z_le_gt_dec (needR P-Z.of_N g1) 0) as [D0|D0];[left;left;lia|].
   destruct (Z_lt_ge_dec (needR P-Z.of_N g1) (2*Z.of_N (LpN (P/2))+11)) as [D1|D1];[left;right;left;lia|].
   destruct (descend P g1 (P/2) ltac:(lia) ltac:(lia) (2*P+2-P/2) ltac:(lia) ltac:(right;lia)) as [(w & W & E & B)|(w & W & (E0 & E1) & Mid)].
   + left. right. right. exists w. split;[exact W|split;[exact E|exact B]].
   + right. right.
     pose proof (lp_mono w (2*P+2) ltac:(lia)) as Mo.
     assert (PP:Z.of_nat P<=Z.of_nat P*Z.of_nat P) by nia.
     assert (G0:0<Z.of_N g1) by (unfold eW in E0;lia).
     specialize (Res G0). assert (Od:eW P w g1 mod 2=1).
     { unfold eW. pose proof (Z.div_mod (Z.of_N g1-needR P) 4 ltac:(lia)) as Dz. rewrite Res in Dz.
       replace (Z.of_N g1+8*Z.of_N (LpN w)-needR P) with (1+(2*((Z.of_N g1-needR P)/4)+4*Z.of_N (LpN w))*2) by lia.
       rewrite Z.mod_add by lia. reflexivity. }
     exists w. split;[lia|]. exact (kwB_of P w g1 L ltac:(lia) (conj E0 E1) Mid Od).
Qed.
