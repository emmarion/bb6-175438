From L3 Require lin3b1_jump lin3e105_skel lin3e107_skel lin3e111_conv lin3e111_marg lin3e123_tg lin3e136_gap lin3e216_room lin3e714_reserve lin3e714_train lin3e82_word lin3e93_sweep lin3f10_guard lin3f14_frozen lin3k_phi lin3v04_frozen lin3v07_marg lin3v07_zero lin3w58_cell lin3w58_desc lin3w58_frzn lin3w58_tight.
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
Lemma vfrzN_mg Hd q Iv p g m : 2 <= q -> Mg (KE, Hd, q, Iv) m -> (BQ q <= m)%Z -> (BQ q <= Z.of_N (6 * LpN p))%Z ->
  nchk p g = true -> Nat.odd (bres Iv) = true ->
  exists s', vfrzN (KE, Hd, q, Iv) p g = Some s' /\ (Mg s' (2 * m - Z.of_N (6 * LpN p) - 40) /\ 2 * zl s' = 4 * zl (KE, Hd, q, Iv))%Z.
Proof.
  Local Transparent BQ.
  intros Hq HM Hm Hh HB HL. unfold BQ in *. cbv zeta in *. polys q.
  pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP. pose proof (p4_pred q ltac:(lia)) as PM. pose proof (p4_pos (q - 1)) as PP1.
  pose proof (bres_lt Iv) as BL. unfold vfrzN. cbv zeta. unfold lval. rewrite HB, HL. cbn [andb].
  assert (B13 : bres Iv = 1 \/ bres Iv = 3) by (destruct (bres Iv) as [|[|[|[|b]]]]; try discriminate HL; lia). clear HL.
  generalize dependent (Z.of_N (6 * LpN p)). intros room Hh.
  destruct Hd as [|hd [|hd2 Hd]]; cbn [Mg] in HM; [| |contradiction].
  - cbn [hv]. destruct HM as [HM|HM]; destruct B13 as [B13|B13]; rewrite B13; fin_mg2.
  - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]]; [| |lia]; destruct B13 as [B13|B13]; rewrite B13; fin_mg2.
Qed.
Lemma vfrzN_sk Hd q Iv p g s' : 1 <= q -> vfrzN (KE, Hd, q, Iv) p g = Some s' -> hok Hd = true ->
  fits s' (KE, flipH (length Hd), (if Nat.eqb (length Hd) 1 then S q else q), 0).
Proof.
  intros Hq HV HH. unfold vfrzN in HV. cbv zeta in HV. pose proof (LpN_m4 p) as LM. destruct (p4_m4 q Hq) as [e4 Ee].
  destruct (nchk p g && Nat.odd (bres Iv))%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [_ CO].
  pose proof (bres_lt Iv) as BL.
  assert (B13 : bres Iv = 1 \/ bres Iv = 3) by (destruct (bres Iv) as [|[|[|[|b]]]]; try discriminate CO; lia). clear CO.
  destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH]; ifs HV; apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); left; (split; [lia|]);
    clear - LM Ee B13; unfold bres in *; rewrite Ee; generalize dependent (LpN p); intros; lia.
Qed.
Local Opaque BQ.
Lemma refrozen_k r X h q p s g :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 nchk p g=true -> margin r X KE h q 1 s ->
 exists a,vfrzN s p g=Some a /\ margin r X KE (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R0 A Q L U G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (B1:bres I=1) by (unfold bokP in R;lia).
 destruct (vfrzN_mg Hd q I p g m ltac:(lia) M B L G ltac:(rewrite B1;reflexivity)) as (a & E & H & T).
 assert (HH:hok Hd=true).
 { destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in M;[reflexivity| |contradiction].
   cbn [hok]. apply Nat.leb_le. lia. }
 exists a. split;[exact E|]. split.
 - pose proof (vfrzN_sk Hd q I p g a ltac:(lia) E HH) as Fi. rewrite Len in Fi. exact Fi.
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. nia.
Qed.
Lemma tight_res p g1 : tightB p g1 = true -> rN (tightX p g1) = 1 /\ rN (tightR p g1) = 0.
Proof.
  intro H. destruct (tightB_ok p g1 H) as (Hp & (_ & _ & B3) & _). destruct (tightY_eq p g1 H) as (PY & _).
  destruct (Lp_mod4 (p + 1) ltac:(lia)) as (a & Ea). pose proof (LpN_eq (p + 1)) as E1.
  assert (B4 : (tightE p g1 mod 4 = 3)%N).
  { apply N2Nat.inj. rewrite N2Nat.inj_mod. exact B3. }
  unfold rN, tightX, tightR. generalize dependent (tightE p g1). intros e. intros.
  pose proof (N.div_mod e 4 ltac:(lia)) as D. rewrite B4 in D. set (d := (e / 4)%N) in *. clearbody d.
  split; [replace (3 * e + 20)%N with (1 + (3 * d + 7) * 4)%N by lia; rewrite N.Div0.mod_add; reflexivity|].
  assert (EQ : exists k, (6 * LpN (p + 1) - 8 * LpN (p - 2) - 2 * e - 20 = k * 4)%N).
  { exists (6 * N.of_nat a - 2 * LpN (p - 2) - 2 * d - 5)%N. lia. }
  destruct EQ as (k & ->). rewrite N.Div0.mod_mul. reflexivity.
Qed.
Theorem tight_word r P p h q c s g1 g2 : let q2 := if Nat.eqb h 1 then S (S (S q)) else S (S q) in
 rOK r -> 128<=P -> p+1<=P -> 66<=q -> q+2*p+6<=limit P -> tightB p g1=true -> (bnE (p+1)<=g2)%N ->
 (BQ (q+2)<=Z.of_N (6*LpN (p-2)))%Z ->
 (BQ (q2+(p-2))<=Z.of_N (tightR p g1))%Z ->
 (BQ (q2+(p-2)+2+(p+1))<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z ->
 (BQ q<=Z.of_N (6*LpN (p-1)))%Z ->
 c=0 \/ c=2 \/ c=4 -> margin r (p4 P) K1 h q c s ->
 exists a,vtight s p g1 g2=Some a /\ margin r (p4 P) KV (flipH h) (q2+2*p+4) (rN (g2-bnE (p+1))) a.
Proof.
 intros q2 R0 L J Q U CB CG Rm RR Gp Rw Cc H.
 pose proof (big_price _ L) as X.
 destruct (tightB_ok p g1 CB) as (Hp & (_ & HE & _) & _). destruct (tight_res p g1 CB) as (RX & RY).
 assert (Q2:S (S q)<=q2<=S (S (S q))) by (unfold q2;destruct (Nat.eqb h 1);lia).
 assert (SZ:(16*p4 (p-1)<=p4 P /\ Z.of_N (6*LpN (p-1))+40<=32*p4 P /\ Z.of_N (6*LpN (p-2))+40<=32*p4 P /\
   Z.of_N (tightX p g1)<=64*p4 P /\ Z.of_N (tightR p g1)<=64*p4 P)%Z).
 { pose proof (lin3e216_room.compare_p4 (p+1) P J) as M.
   assert (E1:(p4 (p+1)=16*p4 (p-1))%Z) by (replace (p+1) with (S (S (p-1))) by lia;rewrite !p4S';lia).
   assert (E2:(p4 (p-1)=3*Z.of_nat (Lp (p-2))+1)%Z) by (replace (p-1) with (S (p-2)) by lia;apply lin3e136_gap.p4_Lp).
   assert (L1:Lp (p-1)=4*Lp (p-2)+1) by (replace (p-1) with (S (p-2)) by lia;reflexivity).
   assert (L3:Lp (p+1)=64*Lp (p-2)+21) by (replace (p+1) with (S (S (S (p-2)))) by lia;cbn [Lp];lia).
   pose proof (LpN_eq (p-2)). pose proof (LpN_eq (p-1)). pose proof (LpN_eq (p+1)).
   unfold tightX,tightR. lia. }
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
 assert (G1:(mkGc KE 1 (S q)<=Z.of_N (tightX p g1))%Z) by exact (N2Z.is_nonneg _).
 destruct (marker_r r (p4 P) KE h (S q) 1 a (tightX p g1) R0 X ltac:(lia) ltac:(discriminate) Ha G1 S3) as (b & Eb & Hb).
 rewrite RX in Hb.
 assert (NC:nchk (p-2) (tightY p g1)=true).
 { unfold nchk. apply andb_true_iff. split;[apply Nat.leb_le;lia|apply N.leb_le;unfold tightY;lia]. }
 destruct (refrozen_k r _ h (S (S q)) (p-2) b (tightY p g1) R0 X ltac:(lia)
   ltac:(replace (S (S q)) with (q+2) by lia;exact Rm) S2 NC Hb) as (e & Ee & He).
 fold q2 in He.
 destruct (units_from r P (flipH h) q2 0 e (p-2) R0 L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left;reflexivity) He) as (d & Ed & Hd).
 destruct (end_false r _ (flipH h) (q2+(p-2)) d (tightR p g1) R0 X ltac:(lia) ltac:(split;[exact RR|exact S4]) Hd) as (u & Eu & Hu).
 rewrite RY in Hu.
 destruct (units_k r P (flipH h) (q2+(p-2)+2) u (p+1) R0 L ltac:(lia) ltac:(lia) ltac:(lia) Hu) as (v & Ev & Hv).
 destruct (end_false_k r _ (flipH h) (q2+(p-2)+2+(p+1)) v (g2-bnE (p+1))%N R0 X ltac:(lia) Gp Hv) as (t & Et & Ht).
 exists t. split.
 - unfold vtight. rewrite CB. apply N.leb_le in CG. rewrite CG. cbn [andb]. rewrite Ea,Eb,Ee,Ed,Eu,Ev. exact Et.
 - replace (q2+2*p+4) with (q2+(p-2)+2+(p+1)+3) by lia. exact Ht.
Qed.
