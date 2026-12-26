(* lin3xs6_z_v07_marg: lin3v07_marg WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v07_marg. *)
From BusyCoq Require BB62 Helper.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_sweep lin3e107_cfold lin3e111_int lin3e111_marg lin3e123_tg lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e126_foldz lin3e131_foldw lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3e123_tg lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3e93_sweep.
From L3 Require Import lin3e82_word lin3e126_foldz lin3e111_conv lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3v07_cell lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3v07_marg.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque vfrzW frz1F.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
Local Open Scope nat_scope.
Local Transparent vfrzW.
Local Open Scope nat_scope.
Local Transparent vfrzW.
Local Transparent BQ.
Local Opaque BQ.
Lemma even_k r X h q p s g c :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN (p-1)))%Z -> (Z.of_N (6*LpN (p-1))+40<=32*X)%Z ->
 bchkG p g=true -> c=0 \/ c=2 \/ c=4 -> margin r X K1 h q c s ->
 exists a,vfrzE s p g=Some a /\ margin r X KE h (S q) 1 a.
Proof.
 intros R0 A Q L U G Cc F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (BL:bres I<4) by (unfold bres;lia).
 assert (B02:Nat.even (bres I)=true).
 { unfold bokP in R. destruct (bres I) as [|[|[|[|b]]]];try reflexivity;exfalso;lia. }
 destruct (frz2F_mg Hd q I (p-1) m ltac:(lia) M B L) as (a & E & H & T).
 assert (HH:hok Hd=true).
 { destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in M;[reflexivity| |contradiction].
   cbn [hok]. apply Nat.leb_le. lia. }
 exists a. unfold vfrzE. rewrite B02,G. split;[exact E|]. split.
 - pose proof (frz2F_sk _ _ _ _ _ E HH) as Fi. rewrite Len in Fi. exact Fi.
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma units_one r P h q s p :
 rOK r -> 128<=P -> p<=P -> 64<=q -> q+p<=limit P ->
 margin r (p4 P) KE h q 1 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) KE h (q+p) (if Nat.eqb p 0 then 1 else 2) d.
Proof.
 intros R0 L J Q U F. destruct p as [|p].
 { exists s. split;[reflexivity|]. rewrite Nat.add_0_r. exact F. }
 assert (G:(mkGc KE 1 q<=Z.of_N (6*LpF p))%Z) by exact (N2Z.is_nonneg _).
 destruct (marker_r r (p4 P) KE h q 1 s (6*LpF p)%N R0 (big_price _ L) Q
   ltac:(discriminate) F G (proj2 (six_bound p P ltac:(lia)))) as (u & E & H).
 rewrite six_res in H. replace (q+S p) with (S q+p) by lia.
 cbn [vtrain dtsN Nat.eqb]. rewrite E.
 exact (scale_six r P KE h p ltac:(unfold rOK in R0;lia) L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Theorem short_word r P p h q c s g :
 rOK r -> 128<=P -> 3<=p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN (p-1)))%Z -> (Z.of_N (6*LpN (p-1))+40<=32*p4 P)%Z -> bchkG p g=true ->
 (BQ (q+p)<=Z.of_N (g-bneedG p)<=64*p4 P)%Z ->
 c=0 \/ c=2 \/ c=4 -> margin r (p4 P) K1 h q c s ->
 exists a,vshort s p g=Some a /\ margin r (p4 P) K1 h (q+p+2) (rN (g-bneedG p)) a.
Proof.
 intros R0 L J Q U Rm Sc G Gp Cc H.
 pose proof (big_price _ L) as X.
 destruct (even_k r _ h q p s g c R0 X ltac:(lia) Rm Sc G Cc H) as (a & Eq & Next).
 destruct (units_one r P h (S q) a (p-1) R0 L ltac:(lia) ltac:(lia) ltac:(lia) Next) as (d & V & Last).
 replace (Nat.eqb (p-1) 0) with false in Last by (symmetry;apply Nat.eqb_neq;lia).
 replace (S q+(p-1)) with (q+p) in Last by lia.
 destruct (end_false r _ h (q+p) d (g-bneedG p)%N R0 X ltac:(lia) Gp Last) as (y & O & End).
 exists y. split;[|exact End]. unfold vshort. rewrite Eq,V. exact O.
Qed.
