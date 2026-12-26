(* lin3xw8b_k1 (lin3xw8b, 2026-12-25): THE K1 LADDER ON EVERY RUNG w <= p - 1 FOR EVERY ODD e, motion and register margin.
   vk1T is lin3xw8_kfold.vk1R with vtlB (the refrozen word met at any residue).  At w = p - 1 with e = 1 mod 4 the first blank 3 e + 20 has residue 3 and the
   register enters the refrozen word on KE at residue 2 (lin3xw8b_two); its exit residue there is 2 instead of 0, and the train behind makes it 2 on every rung.
   kfirst_two  : lin3xw2_kmarg.kfirst_k with the residue c1 = 2 allowed.
   k1T_motion  : StepB;  k1T_word : exit KV, digit 1 - h, q + h + 2p + 6 pairs, residue of the last gap: THE SAME EXIT AS ON THE OTHER RUNGS.  No residue gap is left on the K1 ladder.
   No level, no route.  k1T_word mentions rOK and margin.  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e111_marg lin3d31_child lin3e106_cons lin3e136_gap lin3xi3_cell.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3c2_coll lin3e15_psi lin3e17_any lin3e82_tok lin3e88_dec lin3e90_dig.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry lin3c3_marker lin3d25_train lin3e0_fastphi lin3e17_val lin3e82_word lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e111_conv lin3e93_frz lin3e98_frz0 lin3e93_sweep.
From L3 Require Import lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter.
From L3 Require Import lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3w58_tight lin3xi3_cell lin3f79_pot lin3xt6_core lin3xs8_lad lin3xs8_ladcell lin3xs8_ladfold.
From L3 Require lin3f79_base.
From L3 Require Import lin3e51_blife lin3e51_vbf lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e107_frzv lin3e126_frz2 lin3e126_foldz lin3xw2_touch lin3xw2_wake lin3xw2_tail lin3xw2_fold.

From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife lin3e51_wake lin3e51_wakef lin3e51_vb lin3e90_dig lin3e93_frz lin3e93_sweep lin3s3_fdesc.
From L3 Require Import lin3e136_gap lin3e136_frz lin3e98_frz0 lin3w58_life.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_sweep lin3e107_frzv.
From L3 Require lin3d26_debris.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3xw2_kfold lin3xw8_life lin3xw8_lad.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require Import lin3xw2_tail lin3xw8b_two lin3xw8b_tail.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ vmk vend vtrain vfrzN vfrzA vfrzB.
Section Fold.
From L3 Require Import lin3xw8_kfold.
Definition vk1T (s : sst) (p w : nat) (g1 g2 : N) : option sst :=
  if (k1B p w g1 && N.leb (bnE (p + 1)) g2)%bool then
  match vfk s (kN p w g1) with None => None | Some a => vtlB a (kM p w g1) w (ladY p w g1) (p + 1) (g2 - bnE (p + 1)) end
  else None.
Theorem k1T_motion s p w g1 g2 t : vk1T s p w g1 g2 = Some t -> StepB s (ladO p g1 g2) (ladL p g1 g2) t.
Proof.
  unfold vk1T. intro H.
  destruct (k1B p w g1 && N.leb (bnE (p + 1)) g2)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CG]. apply N.leb_le in CG.
  destruct (vfk s _) as [a|] eqn:E1; [|discriminate].
  pose proof (k1_first s p w g1 g2 a CB CG E1) as F1.
  pose proof (first_join _ _ _ _ _ _ _ F1 (vtlB_okL _ _ _ _ _ _ _ H)) as SL.
  destruct (vtlB_split _ _ _ _ _ _ _ H) as (u & v & S1 & RK & E6 & E7).
  split; [|exact SL]. split; [exact (lin3f79_base.StepOKL_weak _ _ _ _ SL)|]. intro A.
  assert (U : valid u).
  { destruct A as (W & G & R). destruct (F1 W G R) as (R1 & _). destruct (R1 0inf 0 0inf) as (W1 & G1 & n1 & HR1 & _).
    destruct (S1 W1 G1 HR1 0inf 0 0inf) as (W2 & G2 & n2 & HR2 & _). exists W2, G2. exact HR2. }
  pose proof (train_rank _ _ _ E6) as T6. rewrite dtsN_length in T6. pose proof (end_rank _ _ _ _ E7) as T7.
  assert (WK : rank s <= rank a /\ canStart s).
  { clear -E1. destruct s as [[[k hd] q] I]. unfold vfk in E1. destruct k; try discriminate E1.
    destruct (Nat.even (bres I)); [|discriminate]. unfold fz2 in E1; cbv zeta in E1. split.
    - destruct hd as [|x [|y hd]]; price_branches E1.
    - destruct hd as [|x [|y hd]]; lower_cases E1. }
  destruct WK as (WK & FL). destruct (k1B_ok p w g1 CB) as ((Hw & Hp) & HE & Eg).
  assert (WP : (Z.of_nat (ladL p g1 g2) <= 68 * p4 (p + 1) + Z.of_N (g2 - bnE (p + 1)))%Z).
  { pose proof (cell_rate p) as C1. pose proof (cell_rate (p + 1)) as C2.
    assert (P1 : p4 (p + 1) = (4 * p4 p)%Z) by (replace (p + 1) with (S p) by lia; apply lin3e105_skel.p4S'). pose proof (p4_pos p) as P0.
    pose proof (frz_room0 (p + 1)) as HN. pose proof (lin3e106_cons.rl_fz p) as HF.
    assert (Hg1 : N.to_nat g1 <= 8 * Lp p + 4 * p + 12).
    { destruct HE as (_ & HE & _). pose proof (LpN_eq w). pose proof (LpN_eq (p - 1)). unfold bneedG in Eg. rewrite LpF_eq in Eg.
      assert (Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
      generalize dependent (ladE p w g1). intros. lia. }
    unfold ladL, fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *. unfold bnE in *. lia. }
  exact (frozen_cost s (p + 1) (g2 - bnE (p + 1))%N _ v t A FL ltac:(lia) ltac:(lia) ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E6) E7) WP).
Qed.
End Fold.
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e107_sweep lin3e131_foldw.
From L3 Require lin3e0_fastphi lin3e707_train lin3e111_int lin3e136_gap lin3e216_room lin3k_phi lin3c2_phi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e82_word lin3e111_conv lin3e111_marg lin3e123_tg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3v04_frozen lin3xs6_z_v04_frozen lin3v07_zero lin3xs6_z_v07_zero lin3v07_marg lin3xs6_z_v07_marg lin3w58_frzn lin3w58_desc lin3w58_marg lin3xs6_z_w58_marg.
From L3 Require lin3e126_foldz lin3xb8_zeron lin3xi3_marg lin3xs6_z_xi3_marg lin3xs6_rel lin3ya8_z_xs8_ladmarg lin3ya8_z_xb8_zeron.
From L3 Require Import lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold lin3xw2_kfold lin3xw2_marg.
From L3 Require Import lin3xw2_kmarg lin3xw8_life lin3xw8_kfold lin3xw8_marg.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque BQ p4 vmk vtrain vend vfrzN lin3xi3_cell.vlow vfrzA.
From L3 Require Import lin3xw8_kmarg lin3xw8b_marg.
Local Open Scope nat_scope.
Local Opaque vfrzB.
Lemma kfirst_two r X h q c s X0 c1 : h<=1 -> rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N X0)%Z -> (Z.of_N X0+40<=32*X)%Z ->
 rN X0=S c1 -> c1<=2 -> c=0 \/ c=2 \/ c=4 -> margin r X K1 h q c s ->
 exists a,vfk s X0=Some a /\ margin r X KE h (S q) c1 a.
Proof.
 intros H1 R0 A Q L U RX C1 Cc F. destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I]. pose proof F as (-> & Len & -> & R).
 assert (BL:bres I<4) by (unfold bres;lia).
 assert (B02:Nat.even (bres I)=true) by (unfold bokP in R;destruct (bres I) as [|[|[|[|b]]]];try reflexivity;exfalso;lia).
 destruct (fz2_mg Hd q I X0 m ltac:(lia) M B L) as (a & E & HM & HT). exists a. unfold vfk. rewrite B02. split;[exact E|]. split.
 - assert (Br:bres (4*I+2-(Z.of_N X0-3))=c1).
   { unfold bres. pose proof RX as RY. unfold rN in RY. assert (Rz:(Z.of_N X0 mod 4=Z.of_nat (S c1))%Z) by (change 4%Z with (Z.of_N 4);rewrite <-N2Z.inj_mod;lia).
     pose proof (Z.div_mod (Z.of_N X0) 4 ltac:(lia)) as DM. rewrite Rz in DM.
     replace (-(4*I+2-(Z.of_N X0-3)))%Z with (Z.of_nat c1+(Z.of_N X0/4-I-1)*4)%Z by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
   unfold fz2 in E. cbv zeta in E. unfold fits,bokP.
   destruct Hd as [|hd [|hd2 Hd]];cbn [length] in Len;[| |lia];lin3e105_skel.ifs E;apply Some_inj in E;subst a;cbn [length];
    (split;[reflexivity|]);(split;[lia|]);(split;[reflexivity|]);left;(split;[lia|exact Br]).
 - eexists. split;[exact HM|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma k_res p w g1 : kB p w g1=true -> rN (ladX p w g1)=1 /\ rN (ladR p w g1)=0.
Proof.
 intro H. destruct (kB_ok p w g1 H) as ((_ & Hp) & (_ & _ & B3) & _). destruct (kY_eq p w g1 H) as (PY & _).
 destruct (Lp_mod4 (p+1) ltac:(lia)) as (a & Ea). pose proof (LpN_eq (p+1)) as E1.
 assert (B4:(ladE p w g1 mod 4=3)%N) by (apply N2Nat.inj;rewrite N2Nat.inj_mod;exact B3).
 unfold rN,ladX,ladR. generalize dependent (ladE p w g1). intros e. intros.
 pose proof (N.div_mod e 4 ltac:(lia)) as D. rewrite B4 in D. set (d:=(e/4)%N) in *. clearbody d.
 split;[replace (3*e+20)%N with (1+(3*d+7)*4)%N by lia;rewrite N.Div0.mod_add;reflexivity|].
 assert (EQ:exists k,(6*LpN (p+1)-8*LpN w-2*e-20=k*4)%N) by (exists (6*N.of_nat a-2*LpN w-2*d-5)%N;lia).
 destruct EQ as (k & ->). rewrite N.Div0.mod_mul. reflexivity.
Qed.
Theorem k1T_word r P p w h q c s g1 g2 : h<=1 ->
 rOK r -> 128<=P -> p+1<=P -> 64<=q -> q+2*p+8<=limit P -> k1B p w g1=true -> (bnE (p+1)<=g2)%N ->
 (BQ q<=Z.of_N (kN p w g1))%Z -> (BQ (q+(p-w))<=Z.of_N (6*LpN w))%Z -> (BQ (q+h+p)<=Z.of_N (ladR p w g1))%Z ->
 (BQ (q+h+2*p+3)<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z -> c=0 \/ c=2 \/ c=4 ->
 margin r (p4 P) K1 h q c s ->
 exists a,vk1T s p w g1 g2=Some a /\ margin r (p4 P) KV (1-h) (q+h+2*p+6) (rN (g2-bnE (p+1))) a.
Proof.
 intros Hx R0 L J Q U CB CG BZ Bx BR Bg Cc H. pose proof (big_price _ L) as X.
 destruct (k1B_ok p w g1 CB) as ((Hw & Hp) & (_ & HE & _) & _). destruct (k1_res p w g1 CB) as (RX & RX3 & RR). destruct (k1Y_eq p w g1 CB) as (PY & _).
 assert (SZ:(Z.of_N (kN p w g1)+40<=32*p4 P /\ Z.of_N (ladX p w g1)<=64*p4 P /\ Z.of_N (6*LpN w)+40<=32*p4 P /\ Z.of_N (ladR p w g1)<=64*p4 P)%Z).
 { pose proof (lin3e216_room.compare_p4 (p+1) P J) as M.
   assert (E2:(p4 (p+1)=3*Z.of_nat (lin3k_phi.Lp p)+1)%Z) by (replace (p+1) with (S p) by lia;apply lin3e136_gap.p4_Lp).
   assert (L3:lin3k_phi.Lp (p+1)=4*lin3k_phi.Lp p+1) by (replace (p+1) with (S p) by lia;reflexivity).
   assert (L4:lin3k_phi.Lp p=4*lin3k_phi.Lp (p-1)+1) by (replace p with (S (p-1)) at 1 by lia;reflexivity).
   destruct (deep_L w (p-1-w)) as (l3 & Lw1 & Lw2). replace (w+(p-1-w)) with (p-1) in Lw1 by lia.
   pose proof (LpN_eq (p-1)). pose proof (LpN_eq (p+1)). pose proof (LpN_eq w). pose proof (lin3c2_phi.Lp_ge5 p ltac:(lia)).
   clear H R0 BZ Bx BR Bg CB CG Cc U Q RX RX3 RR Hx. unfold kN. unfold ladX,ladR in *. generalize dependent (ladE p w g1). intros. destruct (Nat.eqb (S w) p);lia. }
 destruct SZ as (S1 & S2 & S3 & S4).
 set (c1:=rN (kN p w g1)-1).
 assert (RC:rN (kN p w g1)=S c1 /\ c1<=2 /\ (unit -> S w<>p -> c1=1)).
 { unfold c1,kN. destruct (Nat.eqb (S w) p) eqn:Ew.
   - apply Nat.eqb_eq in Ew. destruct RX as [-> | ->];(split;[lia|split;[lia|intros _;lia]]).
   - assert (E2:rN (6*LpN (p-1))=2) by (unfold rN;pose proof (LpN_m4 (p-1)) as LM;rewrite N.Div0.mul_mod,LM;reflexivity). rewrite E2. split;[lia|split;[lia|intros _ _;lia]]. }
 destruct RC as (RZ & C2 & C1).
 destruct (kfirst_two r _ h q c s (kN p w g1) c1 Hx R0 X Q BZ S1 RZ C2 Cc H) as (a & Ea & Ma).
 destruct (tail_wordB r P w h (S q) c1 a (kM p w g1) (ladX p w g1) (p-1-w) (ladR p w g1) (p+1) (g2-bnE (p+1))%N) as (t & Et & Mt);
  try assumption;try lia.
 - unfold kM. destruct (Nat.eqb (S w) p) eqn:E;[left;apply Nat.eqb_eq in E;repeat split;lia|right;apply Nat.eqb_neq in E].
   replace (p-1-w-1) with (p-2-w) by lia. rewrite (C1 tt E). repeat split;try lia;exact RX.
 - replace (S q+(p-1-w)) with (q+(p-w)) by lia. exact Bx.
 - replace (S q+(p-1-w)+h+w) with (q+h+p) by lia. split;[exact BR|exact S4].
 - replace (S q+(p-1-w)+h+w+2+(p+1)) with (q+h+2*p+3) by lia. exact Bg.
 - exists t. split.
   + unfold vk1T. rewrite CB. apply N.leb_le in CG. rewrite CG. cbn [andb]. rewrite Ea. exact Et.
   + replace (S q+(p-1-w)+h+w+(p+1)+5) with (q+h+2*p+6) in Mt by lia. exact Mt.
Qed.
