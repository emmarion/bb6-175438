(* lin3xs6_z_w58_marg: lin3w58_marg WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w58_marg. *)
From L3 Require lin3b1_jump lin3e105_skel lin3e107_skel lin3e111_conv lin3e111_marg lin3e123_tg lin3e136_gap lin3e216_room lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e82_word lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3k_phi lin3v04_frozen lin3xs6_z_v04_frozen lin3v07_marg lin3xs6_z_v07_marg lin3v07_zero lin3xs6_z_v07_zero lin3w58_cell lin3w58_desc lin3w58_frzn lin3w58_tight.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e105_skel lin3e107_skel lin3e111_marg lin3e123_tg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3e123_tg lin3e107_skel lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3e93_sweep.
From L3 Require Import lin3e82_word lin3e111_conv lin3e93_sweep.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump lin3k_phi lin3v07_zero lin3xs6_z_v07_zero lin3v07_marg lin3xs6_z_v07_marg lin3w58_frzn lin3w58_desc lin3w58_cell lin3e93_sweep.
From L3 Require Import lin3v04_frozen lin3xs6_z_v04_frozen lin3w58_tight lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3w58_marg.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
Local Open Scope nat_scope.
Local Opaque BQ p4 vmk vtrain vend.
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
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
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
   - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc. }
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
