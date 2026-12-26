From L3 Require lin3e0_fastphi lin3e707_train lin3e111_int lin3b1_jump lin3e105_skel lin3e107_skel lin3e111_conv lin3e111_marg lin3e123_tg lin3e136_gap lin3e216_room lin3e714_reserve lin3e714_train lin3e82_word lin3e93_sweep lin3f10_guard lin3f14_frozen lin3k_phi lin3v04_frozen lin3v07_marg lin3v07_zero lin3w58_cell lin3w58_desc lin3w58_frzn lin3w58_tight.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e105_skel lin3e107_skel lin3e111_marg lin3e123_tg lin3e714_reserve lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
From L3 Require Import lin3e111_marg lin3e123_tg lin3e107_skel lin3f10_guard lin3f14_frozen lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
From L3 Require Import lin3e82_word lin3e111_conv lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump lin3k_phi lin3v07_zero lin3v07_marg lin3w58_frzn lin3w58_desc lin3w58_cell lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque BQ p4 vmk vtrain vend.
From L3 Require Import lin3v04_frozen lin3w58_tight lin3e93_sweep.
From L3 Require Import lin3w58_marg lin3f14_frozen lin3f10_guard lin3xs8_lad lin3xs8_ladcell lin3xs8_ladfold.
(* lin3xs8_ladmarg (gen_lad.py from lin3w58_marg.v): register margin through the ladder fold, small register at any level w.  Mentions the old register base (rOK, margin). *)
Lemma units_h r X k h w i : forall q c s P, rOK r -> (64<=X)%Z -> X=p4 P -> w+i+1<=P -> 64<=q -> c=1 \/ c=2 -> k=KE ->
 margin r X k h q c s -> exists d,vtrain s (hsL w i)=Some d /\ exists c1,(c1=1 \/ c1=2) /\ margin r X k h (q+i) c1 d.
Proof.
 induction i as [|i IH];intros q c s P R0 X0 EX WP Q Cc -> F.
 - exists s. split;[reflexivity|]. exists c. rewrite Nat.add_0_r. split;[exact Cc|exact F].
 - assert (G:(mkGc KE c q<=Z.of_N (6*lin3e0_fastphi.LpF (w+S i)))%Z) by (destruct Cc;subst c;exact (N2Z.is_nonneg _)).
   destruct (marker_r r X KE h q c s (6*lin3e0_fastphi.LpF (w+S i))%N R0 X0 Q ltac:(discriminate) F G ltac:(rewrite EX;exact (proj2 (lin3e707_train.six_bound (w+S i) P ltac:(lia))))) as (u & Eu & H).
   rewrite lin3e111_int.six_res in H.
   destruct (IH (S q) 2 u P R0 X0 EX ltac:(lia) ltac:(lia) ltac:(right;reflexivity) eq_refl H) as (d & Ed & c1 & C1 & Hd).
   exists d. split;[cbn [vtrain hsL];rewrite Eu;exact Ed|]. exists c1. split;[exact C1|]. replace (q+S i) with (S q+i) by lia. exact Hd.
Qed.
Lemma lad_res p w g1 : ladB p w g1 = true -> rN (ladX p w g1) = 1 /\ rN (ladR p w g1) = 0.
Proof.
  intro H. destruct (ladB_ok p w g1 H) as ((_ & Hp) & (_ & _ & B3) & _). destruct (ladY_eq p w g1 H) as (PY & _).
  destruct (Lp_mod4 (p + 1) ltac:(lia)) as (a & Ea). pose proof (LpN_eq (p + 1)) as E1.
  assert (B4 : (ladE p w g1 mod 4 = 3)%N).
  { apply N2Nat.inj. rewrite N2Nat.inj_mod. exact B3. }
  unfold rN, ladX, ladR. generalize dependent (ladE p w g1). intros e. intros.
  pose proof (N.div_mod e 4 ltac:(lia)) as D. rewrite B4 in D. set (d := (e / 4)%N) in *. clearbody d.
  split; [replace (3 * e + 20)%N with (1 + (3 * d + 7) * 4)%N by lia; rewrite N.Div0.mod_add; reflexivity|].
  assert (EQ : exists k, (6 * LpN (p + 1) - 8 * LpN w - 2 * e - 20 = k * 4)%N).
  { exists (6 * N.of_nat a - 2 * LpN w - 2 * d - 5)%N. lia. }
  destruct EQ as (k & ->). rewrite N.Div0.mod_mul. reflexivity.
Qed.
Theorem lad_word r P p w h q c s g1 g2 : let q2 := if Nat.eqb h 1 then S (S (S q)) else S (S q) in
 rOK r -> 128<=P -> p+1<=P -> 66<=q -> q+2*p+6<=limit P -> ladB p w g1=true -> (bnE (p+1)<=g2)%N ->
 (BQ (q+(p-2-w)+2)<=Z.of_N (6*LpN w))%Z ->
 (BQ (q2+(p-2))<=Z.of_N (ladR p w g1))%Z ->
 (BQ (q2+(p-2)+2+(p+1))<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z ->
 (BQ q<=Z.of_N (6*LpN (p-1)))%Z ->
 c=0 \/ c=2 \/ c=4 -> margin r (p4 P) K1 h q c s ->
 exists a,vlad s p w g1 g2=Some a /\ margin r (p4 P) KV (flipH h) (q2+2*p+4) (rN (g2-bnE (p+1))) a.
Proof.
 intros q2 R0 L J Q U CB CG Rm RR Gp Rw Cc H.
 pose proof (big_price _ L) as X.
 destruct (ladB_ok p w g1 CB) as ((Hw & Hp) & (_ & HE & _) & _). destruct (lad_res p w g1 CB) as (RX & RY).
 assert (Q2:S (S q)<=q2<=S (S (S q))) by (unfold q2;destruct (Nat.eqb h 1);lia).
 assert (SZ:(16*p4 (p-1)<=p4 P /\ Z.of_N (6*LpN (p-1))+40<=32*p4 P /\ Z.of_N (6*LpN w)+40<=32*p4 P /\
   Z.of_N (ladX p w g1)<=64*p4 P /\ Z.of_N (ladR p w g1)<=64*p4 P)%Z).
 { pose proof (lin3e216_room.compare_p4 (p+1) P J) as M.
   assert (E1:(p4 (p+1)=16*p4 (p-1))%Z) by (replace (p+1) with (S (S (p-1))) by lia;rewrite !p4S';lia).
   assert (E2:(p4 (p-1)=3*Z.of_nat (Lp (p-2))+1)%Z) by (replace (p-1) with (S (p-2)) by lia;apply lin3e136_gap.p4_Lp).
   assert (L1:Lp (p-1)=4*Lp (p-2)+1) by (replace (p-1) with (S (p-2)) by lia;reflexivity).
   assert (L3:Lp (p+1)=64*Lp (p-2)+21) by (replace (p+1) with (S (S (S (p-2)))) by lia;cbn [Lp];lia).
   pose proof (LpN_eq (p-2)). pose proof (LpN_eq w). destruct (deep_L w (p-2-w)) as (l3 & Lw1 & Lw2). replace (w+(p-2-w)) with (p-2) in Lw1 by lia. pose proof (LpN_eq (p-1)). pose proof (LpN_eq (p+1)).
   unfold ladX,ladR. lia. }
 destruct SZ as (_ & S1 & S2 & S3 & S4).
 assert (WK:exists a,vwakeT s p=Some a /\ margin r (p4 P) KE h (S q) 1 a).
 { destruct (bounds_r r (p4 P) K1 h q c s R0 X ltac:(lia) H) as (m & M & B & D).
   destruct H as (F & _). destruct s as [[[j Hd] v] I].
   pose proof F as (-> & Len & -> & R).
   assert (BL:bres I<4) by (unfold bres;lia).
   assert (B02:Nat.even (bres I)=true).
   { unfold bokP in R. destruct (bres I) as [|[|[|[|b]]]];try reflexivity;exfalso;lia. }
   destruct (frz2F_mg Hd q I (p-1) m ltac:(lia) M B Rw) as (a & E & H & T).
   assert (HH:hok Hd=true).
   { destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in M;[reflexivity| |contradiction].
     cbn [hok]. apply Nat.leb_le. lia. }
   exists a. unfold vwakeT. rewrite B02. split;[exact E|]. split.
   - pose proof (frz2F_sk _ _ _ _ _ E HH) as Fi. rewrite Len in Fi. exact Fi.
   - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. nia. }
 destruct WK as (a & Ea & Ha).
 assert (G1:(mkGc KE 1 (S q)<=Z.of_N (ladX p w g1))%Z) by exact (N2Z.is_nonneg _).
 destruct (units_h r (p4 P) KE h w (p-2-w) (S q) 1 a P R0 X eq_refl ltac:(lia) ltac:(lia) ltac:(left;reflexivity) eq_refl Ha) as (a1 & Ea1 & cc & Hcc & Ha1).
 destruct (marker_r r (p4 P) KE h (S q+(p-2-w)) cc a1 (ladX p w g1) R0 X ltac:(lia) ltac:(discriminate) Ha1 ltac:(destruct Hcc as [->| ->];exact G1) S3) as (b & Eb & Hb).
 rewrite RX in Hb.
 assert (NC:nchk w (ladY p w g1)=true).
 { unfold nchk. apply andb_true_iff. split;[apply Nat.leb_le;lia|apply N.leb_le;unfold ladY;lia]. }
 destruct (refrozen_k r _ h (S (S q+(p-2-w))) w b (ladY p w g1) R0 X ltac:(lia)
   ltac:(replace (S (S q+(p-2-w))) with (q+(p-2-w)+2) by lia;exact Rm) S2 NC Hb) as (e & Ee & He).
 assert (Q3:(if Nat.eqb h 1 then S (S (S q+(p-2-w))) else S (S q+(p-2-w)))=q2+(p-2-w)) by (unfold q2;destruct (Nat.eqb h 1);lia). rewrite Q3 in He.
 destruct (units_from r P (flipH h) (q2+(p-2-w)) 0 e w R0 L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left;reflexivity) He) as (d & Ed & Hd).
 replace (q2+(p-2-w)+w) with (q2+(p-2)) in Hd by lia.
 destruct (end_false r _ (flipH h) (q2+(p-2)) d (ladR p w g1) R0 X ltac:(lia) ltac:(split;[exact RR|exact S4]) Hd) as (u & Eu & Hu).
 rewrite RY in Hu.
 destruct (units_k r P (flipH h) (q2+(p-2)+2) u (p+1) R0 L ltac:(lia) ltac:(lia) ltac:(lia) Hu) as (v & Ev & Hv).
 destruct (end_false_k r _ (flipH h) (q2+(p-2)+2+(p+1)) v (g2-bnE (p+1))%N R0 X ltac:(lia) Gp Hv) as (t & Et & Ht).
 exists t. split.
 - unfold vlad. rewrite CB. apply N.leb_le in CG. rewrite CG. cbn [andb]. rewrite Ea,Ea1,Eb,Ee,Ed,Eu,Ev. exact Et.
 - replace (q2+2*p+4) with (q2+(p-2)+2+(p+1)+3) by lia. exact Ht.
Qed.
