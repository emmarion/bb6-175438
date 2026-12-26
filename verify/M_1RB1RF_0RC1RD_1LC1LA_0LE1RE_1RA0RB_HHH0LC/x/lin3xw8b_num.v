(* lin3xw8b_num (lin3xw8b, 2026-12-25): WHICH RUNG OF THE KE LADDER TAKES A REST g1, with floors of polynomial size in place of 4^(P/2).  Pure arithmetic, no machine.
   thinF P = 2048 (limit P + 2)^4, limit P = (4P+16)^2: a bound of the cost BQ of every register size the walk meets (cost_F), below 4^(P/2)/1000 (F_half).
   lowW w  = 16 w^2 + 32 w + 28: the floor of lin3xw8_life.bandR at the level w (a bound of the life of the small register, not of the main register).
   needR, eW as in lin3xw8_pick: need of the word of size 2P + 2, e_w = g1 + 8 L_w - need.
   thin7 P g1, the explicit thin set:
     (a) g1 < thinF P                                 almost nothing is left of the fee;
     (b) - thinF P < need - g1 < 2 thinF P            the rest holds the word, or misses it, by less than the cost of the register;
     (c) some w with thinF P <= 6 L_w and w <= 2P + 2, e_w <= 6 L_w - 11, and either w <= 2P + 1 and -13 < e_w < lowW w, or 3 L_w - 12 < e_w < 3 L_w + 5 w.
   Every window has polynomial width in P (lin3xw8_pick.thinRest: 4^P and 4^(P/2)).
   pick7: thin7, or the rest holds the word with thinF P to spare, or some rung takes it.  PROVED. *)
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e93_sweep lin3e105_skel lin3v07_zero lin3e20_zone.
From L3 Require lin3e111_conv lin3e111_marg lin3w58_life lin3e93_frz lin3xw2_fold lin3xw8_fold lin3xv7_num lin3xu3_num lin3e123_tg lin3x11_debris lin3k_phi lin3e35_kap lin3e714_train lin3e707_cost lin3e35_hcr.
From L3 Require Import lin3xw8_pick.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Local Notation BQ := lin3e111_marg.BQ.
Definition thinF P : Z := 2048*(Z.of_nat (lin3e714_train.limit P)+2)^4.
Definition lowW (w:nat) : Z := 16*(Z.of_nat w*Z.of_nat w)+32*Z.of_nat w+28.
Lemma cost_F P q : (q<=lin3e714_train.limit P)%nat -> BQ q<=thinF P.
Proof.
 intro H. pose proof (lin3e123_tg.BQ_poly q) as B. unfold thinF.
 assert (M:(Z.of_nat q+2)^4<=(Z.of_nat (lin3e714_train.limit P)+2)^4) by (apply Z.pow_le_mono_l;lia). lia.
Qed.
Lemma F_half P : (512<=P)%nat -> 1000*thinF P<=p4 (P/2).
Proof.
 unfold thinF,lin3e714_train.limit. intro L. set (y:=(P/2)%nat). set (z:=(y/2)%nat). set (q:=((4*P+16)^2)%nat).
 assert (Dv:(P<=4*z+3 /\ 128<=z)%nat).
 { pose proof (Nat.div_mod P 2 ltac:(lia)). pose proof (Nat.mod_upper_bound P 2 ltac:(lia)). pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.mod_upper_bound y 2 ltac:(lia)). unfold z,y in *. lia. }
 pose proof (lin3e123_tg.pow4_grow z ltac:(lia)) as A. change (2^43) with 8796093022208 in A.
 pose proof (lin3e707_cost.half_square y) as D. fold z in D. cbv zeta in D.
 assert (N:Z.of_nat q+2<=400*(Z.of_nat z+2)^2).
 { assert (T:(4*P+16+1<=20*(z+2))%nat) by lia. unfold q. rewrite Nat.pow_2_r,Nat2Z.inj_mul.
   assert (S1:(Z.of_nat (4*P+16)+1)^2<=(20*(Z.of_nat z+2))^2) by (apply Z.pow_le_mono_l;lia). clear A D. set (w:=Z.of_nat (4*P+16)) in *. nia. }
 assert (B:(Z.of_nat q+2)^4<=(400*(Z.of_nat z+2)^2)^4) by (apply Z.pow_le_mono_l;lia).
 assert (C:0<=(Z.of_nat z+2)^4) by (apply Z.pow_nonneg;lia).
 assert (Sq:(8796093022208*(Z.of_nat z+2)^4)*(8796093022208*(Z.of_nat z+2)^4)<=2*p4 z*(2*p4 z)) by (apply Z.mul_le_mono_nonneg;lia).
 replace ((400*(Z.of_nat z+2)^2)^4) with (25600000000*((Z.of_nat z+2)^4*(Z.of_nat z+2)^4)) in B by ring.
 replace (2*p4 z*(2*p4 z)) with (4*(p4 z*p4 z)) in Sq by ring. rewrite Z.mul_shuffle0 in Sq. lia.
Qed.
(* the floor of the small register at any level of the ladder is below the cost of the main register *)
Lemma low_F P w : (w<=2*P+2)%nat -> 1000<=thinF P /\ lowW w<=thinF P.
Proof.
 intro H. unfold thinF,lowW,lin3e714_train.limit. rewrite Nat.pow_2_r,Nat2Z.inj_mul. set (u:=Z.of_nat (4*P+16)*Z.of_nat (4*P+16)+2).
 assert (U:2<=u /\ Z.of_nat w*Z.of_nat w+Z.of_nat w<=u) by (unfold u;nia).
 assert (V:8*u<=u^4). { replace (u^4) with (u*(u*(u*u))) by ring. assert (4<=u*u) by nia. assert (8<=u*(u*u)) by nia. nia. }
 lia.
Qed.
Lemma polyL_low w : Z.of_nat (lin3w58_life.polyL w+12*w)=2*lowW w.
Proof. unfold lowW,lin3w58_life.polyL,lin3e93_frz.mf. nia. Qed.
(* the lowest rung whose refrozen word is long enough for the register *)
Lemma lowest F : forall n,F<=6*Z.of_N (LpN n) -> exists w,(w<=n)%nat /\ F<=6*Z.of_N (LpN w) /\ (w=0%nat \/ 6*Z.of_N (LpN (w-1))<F).
Proof.
 induction n as [|n IH];intro H;[exists 0%nat;split;[lia|split;[exact H|left;reflexivity]]|].
 destruct (Z_le_gt_dec F (6*Z.of_N (LpN n))) as [A|A];[destruct (IH A) as (w & W & B);exists w;split;[lia|exact B]|].
 exists (S n). split;[lia|]. split;[exact H|right]. replace (S n-1)%nat with n by lia. lia.
Qed.
Lemma half_L w : p4 w<=6*Z.of_N (LpN w).
Proof. pose proof (lin3e35_hcr.pow4_L w) as E. rewrite <-p4_eq,p4S' in E. pose proof (lin3e111_conv.p4_pos w). lia. Qed.
Lemma low_rung P : (512<=P)%nat -> exists w,(2<=w<=P/2)%nat /\ thinF P<=6*Z.of_N (LpN w) /\ 2*Z.of_N (LpN w)+11<=2*thinF P.
Proof.
 intro L. pose proof (F_half P L) as H. pose proof (half_L (P/2)) as H2. destruct (low_F P 0 ltac:(lia)) as (K & _).
 destruct (lowest (thinF P) (P/2) ltac:(lia)) as (w & W & A & B).
 assert (W2:(2<=w)%nat).
 { destruct w as [|[|w]];[exfalso;change (Z.of_N (LpN 0)) with 1 in A;lia|exfalso;change (Z.of_N (LpN 1)) with 5 in A;lia|lia]. }
 exists w. split;[lia|]. split;[exact A|]. destruct B as [B|B];[lia|]. replace w with (S (w-1)) by lia. rewrite LpN_S. lia.
Qed.
Definition midW w (e:Z) : Prop := 3*Z.of_N (LpN w)-12<e<3*Z.of_N (LpN w)+5*Z.of_nat w.
Definition thin7 P (g1:N) : Prop :=
 let d:=needR P-Z.of_N g1 in
 Z.of_N g1<thinF P \/ (-thinF P<d<2*thinF P) \/
 exists w,thinF P<=6*Z.of_N (LpN w) /\ (w<=2*P+2)%nat /\ eW P w g1<=6*Z.of_N (LpN w)-11 /\
  (((w<=2*P+1)%nat /\ -13<eW P w g1<lowW w) \/ midW w (eW P w g1)).
Definition good7 P w g1 : Prop := lowW w<=eW P w g1<=6*Z.of_N (LpN w)-11 /\ ~midW w (eW P w g1) /\ (w=(2*P+2)%nat -> thinF P<=eW P w g1).
Lemma rung7 P w g1 : (2<=w<=2*P+2)%nat -> good7 P w g1 -> eW P w g1 mod 2=1 ->
 lin3xw8_fold.kwB (2*P+2) w g1=true /\ Z.of_N (lin3xw2_fold.keE (2*P+2) w g1)=eW P w g1.
Proof.
 intros W ((E0 & E1) & Mid & _) Od. pose proof (LpN_eq w) as Ew. pose proof (polyL_low w) as Pl. unfold midW in Mid.
 assert (L0:0<=lowW w) by (unfold lowW;nia).
 assert (Ke:Z.of_N (lin3xw2_fold.keE (2*P+2) w g1)=eW P w g1) by (unfold lin3xw2_fold.keE,eW,needR in *;lia).
 split;[|exact Ke]. unfold lin3xw8_fold.kwB. cbv zeta.
 repeat rewrite andb_true_iff. rewrite orb_true_iff, andb_true_iff. rewrite !Nat.leb_le, !N.leb_le, N.eqb_eq.
 assert (Md:(lin3xw2_fold.keE (2*P+2) w g1 mod 2=1)%N) by (apply N2Z.inj;rewrite N2Z.inj_mod;rewrite Ke;exact Od).
 split;[|exact Md]. split;[split;[split;[lia|unfold eW,needR in *;lia]|lia]|lia].
Qed.
Lemma descend7 P g1 w0 : needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4 -> (2<=w0)%nat -> 2*Z.of_N (LpN w0)+11<=needR P-Z.of_N g1 -> thinF P<=Z.of_N g1 ->
 forall i,(w0+i<=2*P+2)%nat -> (-13<eW P (w0+i) g1 \/ (w0+i=2*P+2)%nat) ->
 (exists w,(w0<=w<=2*P+2)%nat /\ eW P w g1<=6*Z.of_N (LpN w)-11 /\ (((w<=2*P+1)%nat /\ -13<eW P w g1<lowW w) \/ midW w (eW P w g1))) \/ (exists w,(w0<=w<=2*P+2)%nat /\ good7 P w g1).
Proof.
 intros Nd W2 D1 G. induction i as [|i IH];intros Wi Hi.
 all:match goal with _:_ \/ (?a=_)%nat |- _ => set (w:=a) in * end.
 all:assert (Top:w=(2*P+2)%nat -> thinF P<=eW P w g1) by (intro Ew;unfold eW;rewrite Ew,Nd;lia).
 all:assert (Stop:eW P w g1<=6*Z.of_N (LpN w)-11 ->
   (exists w,(w0<=w<=2*P+2)%nat /\ eW P w g1<=6*Z.of_N (LpN w)-11 /\ (((w<=2*P+1)%nat /\ -13<eW P w g1<lowW w) \/ midW w (eW P w g1))) \/ (exists w,(w0<=w<=2*P+2)%nat /\ good7 P w g1)).
 1,3:intro E;destruct (Z_lt_ge_dec (eW P w g1) (lowW w)) as [B|B].
 1,3:left;exists w;(split;[unfold w in *;lia|split;[exact E|left]]);destruct Hi as [Hi|Hi];[|exfalso;destruct (low_F P w ltac:(lia)) as (_ & LF);specialize (Top Hi);lia];
   (split;[|lia]);destruct (Nat.eq_dec w (2*P+2)) as [Ew|Ew];[exfalso;destruct (low_F P w ltac:(lia)) as (_ & LF);specialize (Top Ew);lia|lia].
 1,2:destruct (Z_lt_ge_dec (3*Z.of_N (LpN w)-12) (eW P w g1)) as [M1|M1];[destruct (Z_lt_ge_dec (eW P w g1) (3*Z.of_N (LpN w)+5*Z.of_nat w)) as [M2|M2]|].
 1,4:left;exists w;(split;[unfold w in *;lia|split;[exact E|right;unfold midW;lia]]).
 1-4:right;exists w;(split;[unfold w in *;lia|split;[lia|split;[unfold midW;lia|exact Top]]]).
 - apply Stop. unfold w in *. rewrite Nat.add_0_r in *. unfold eW. lia.
 - destruct (Z_le_gt_dec (eW P w g1) (6*Z.of_N (LpN w)-11)) as [E|E];[exact (Stop E)|].
   apply IH;[lia|left]. assert (Ew:w=S (w0+i)) by (unfold w;lia). rewrite Ew in E. rewrite (eW_down P (w0+i) g1). lia.
Qed.
Definition room7 P (g1:N) (r:nat) : Prop := (bnE (2*P+2)<=g1)%N /\ rN (g1-bnE (2*P+2))=r /\ thinF P<=Z.of_N (g1-bnE (2*P+2))<=64*p4 (Pnx P).
Definition rung_takes P (g1:N) : Prop := exists w,thinF P<=6*Z.of_N (LpN w) /\ lin3xw8_fold.kwB (2*P+2) w g1=true /\ (w=(2*P+2)%nat -> thinF P<=Z.of_N (lin3xw2_fold.keE (2*P+2) w g1)).
Theorem pick7 P g1 : (512<=P)%nat -> needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4 ->
 ((0<Z.of_N g1)%Z -> (Z.of_N g1-needR P) mod 4=1) -> Z.of_N g1<=64*p4 (Pnx P) ->
 thin7 P g1 \/ room7 P g1 1 \/ rung_takes P g1.
Proof.
 intros L Nd Res Up. destruct (low_F P 0 ltac:(lia)) as (K & _).
 destruct (Z_lt_ge_dec (Z.of_N g1) (thinF P)) as [G|G];[left;left;exact G|]. specialize (Res ltac:(lia)).
 destruct (Z_le_gt_dec (needR P-Z.of_N g1) (-thinF P)) as [D|D].
 - right. left. assert (Le:(bnE (2*P+2)<=g1)%N) by (unfold needR in *;lia).
   split;[exact Le|]. split.
   + apply (lin3xu3_num.rN_of _ 1 ltac:(lia)). rewrite N2Z.inj_sub by exact Le. unfold needR in Res. exact Res.
   + rewrite N2Z.inj_sub by exact Le. unfold needR in *. pose proof (N2Z.is_nonneg (bnE (2*P+2))). lia.
 - destruct (Z_lt_ge_dec (needR P-Z.of_N g1) (2*thinF P)) as [D1|D1];[left;right;left;lia|].
   destruct (low_rung P L) as (w0 & (W2 & Wh) & F0 & L0).
   assert (Wp:(w0<=2*P+2)%nat) by (pose proof (Nat.div_mod P 2 ltac:(lia));lia).
   destruct (descend7 P g1 w0 Nd W2 ltac:(lia) ltac:(lia) (2*P+2-w0) ltac:(lia) ltac:(right;lia)) as [(w & W & E & B)|(w & W & Gd)].
   + left. right. right. exists w. pose proof (lp_mono w0 w ltac:(lia)) as Mo. split;[lia|]. split;[lia|]. split;[exact E|exact B].
   + right. right. pose proof (lp_mono w0 w ltac:(lia)) as Mo.
     assert (Od:eW P w g1 mod 2=1).
     { unfold eW. pose proof (Z.div_mod (Z.of_N g1-needR P) 4 ltac:(lia)) as Dz. rewrite Res in Dz.
       replace (Z.of_N g1+8*Z.of_N (LpN w)-needR P) with (1+(2*((Z.of_N g1-needR P)/4)+4*Z.of_N (LpN w))*2) by lia.
       rewrite Z.mod_add by lia. reflexivity. }
     destruct (rung7 P w g1 ltac:(lia) Gd Od) as (CB & Ke). exists w. split;[lia|]. split;[exact CB|]. rewrite Ke. exact (proj2 (proj2 Gd)).
Qed.
(* the new thin set lies inside the old one *)
Theorem thin7_sub P g1 : (512<=P)%nat -> needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4 -> thin7 P g1 -> thinRest P g1.
Proof.
 intros L Nd T. pose proof (F_half P L) as H. pose proof (half_L (P/2)) as H2. destruct (low_F P 0 ltac:(lia)) as (K & _).
 assert (F6:6*Z.of_nat P<=thinF P).
 { unfold thinF,lin3e714_train.limit. rewrite Nat.pow_2_r,Nat2Z.inj_mul. set (u:=Z.of_nat (4*P+16)*Z.of_nat (4*P+16)+2).
   assert (U:2<=u /\ Z.of_nat P<=u) by (unfold u;nia). assert (V:8*u<=u^4). { replace (u^4) with (u*(u*(u*u))) by ring. assert (4<=u*u) by nia. assert (8<=u*(u*u)) by nia. nia. } lia. }
 pose proof (lin3x11_debris.p4_mono (P/2) P ltac:(apply Nat.Div0.div_le_upper_bound;lia)) as Mh.
 pose proof (Nat.div_mod P 2 ltac:(lia)) as Dv. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as Dm.
 pose proof (lp_mono (P/2) (2*P+2) ltac:(lia)) as M2.
 unfold thinRest. cbv zeta. destruct T as [T|[T|(w & A & W & E & B)]].
 - right. right. exists (2*P+2)%nat. split;[lia|]. assert (Ew:eW P (2*P+2) g1=Z.of_N g1+6*Z.of_nat P+4) by (unfold eW;lia).
   split;[lia|]. left. split;[right;reflexivity|]. lia.
 - destruct (Z_le_gt_dec (needR P-Z.of_N g1) 0) as [D|D];[left;lia|right;left;lia].
 - destruct (le_lt_dec (P/2) w) as [Wh|Wh].
   + right. right. exists w. split;[lia|]. split;[exact E|]. destruct B as [(W1 & B)|B];[left|right;exact B].
     destruct (low_F P w W) as (_ & LF). split;[left;lia|lia].
   + right. left. pose proof (lp_mono (S w) (P/2) ltac:(lia)) as M. rewrite LpN_S in M.
     assert (E2:-13<eW P w g1) by (destruct B as [B|B];unfold midW in *;lia). unfold eW in *. lia.
Qed.
