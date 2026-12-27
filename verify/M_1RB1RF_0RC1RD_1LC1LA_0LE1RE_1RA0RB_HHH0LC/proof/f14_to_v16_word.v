(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e202_to_i05_turn
 e26_to_e485_digits e448_to_f23_slots e51_to_e111_item e714_to_x04_gap e84_to_e714_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3f14_frozen.
Import lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e111_int lin3e707_train lin3e714_reserve lin3e714_train lin3e131_foldw
 lin3e731_render lin3e131_tgw lin3e136_foldv lin3e111_marg lin3e123_tg lin3e107_skel lin3f10_guard lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX vmk vend frz1F p4 BQ.
Lemma end_false r X h q s g :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X KE h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X K1 h (q+2) (rN g) a.
Proof.
 intros R0 A Q [L U] F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kend (KE,h,q,2) false (rN g)=Some (K1,h,2+q,rN g)) by reflexivity.
 destruct (vend_mg KE Hd q I false g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - replace (q+2) with (2+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold rOK,keep,endM,endR in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma frozen_e r X h q p s g :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> margin r X KE h q 3 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\
  margin r X KE (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R0 A Q L U G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kfrzX (KE,h,q,3)=Some (KE,flipH h,(if Nat.eqb h 1 then S q else q),0)) by reflexivity.
 destruct (vfrzX_mg KE Hd q I p g m ltac:(lia) M B L G
   (kfrzX_law _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - eapply vfrzX_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold rOK,keep,frzM,frzroom in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma frozen_v r X h q p s g :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> margin r X KV h q 3 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\
  margin r X KE (flipH h) (if Nat.eqb h 1 then q else q-1) 4 a.
Proof.
 intros R0 A Q L U G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 destruct F as (-> & E & -> & H).
 assert (Y:bres I=3) by (unfold bokP in H;lia).
 destruct (frzv3F_mg Hd q I p m ltac:(lia) M B L ltac:(lia)) as (a & J & T & V).
 exists a. unfold vfrzW,pW,bnW,isW. rewrite Y,G. cbn [Nat.eqb orb].
 split;[exact J|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - pose proof (frzv3F_sk _ _ _ _ _ J ltac:(lia)) as Fits. rewrite E in Fits. exact Fits.
 - eexists. split;[exact T|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma units_from r P h q c s p :
 rOK r -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P -> (c=0 \/ c=4) ->
 margin r (p4 P) KE h q c s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) KE h (q+p) 2 d.
Proof.
 intros R0 L J Q U Cc F. destruct p as [|p];[lia|].
 assert (G:(mkGc KE c q<=Z.of_N (6*LpF p))%Z) by (destruct Cc;subst c;exact (N2Z.is_nonneg _)).
 destruct (marker_r r (p4 P) KE h q c s (6*LpF p)%N R0 (big_price _ L) Q
   ltac:(discriminate) F G (proj2 (six_bound p P ltac:(lia)))) as (u & E & H).
 rewrite six_res in H. replace (q+S p) with (S q+p) by lia.
 cbn [vtrain dtsN]. rewrite E.
 exact (scale_six r P KE h p ltac:(unfold rOK in R0;lia) L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Theorem frozen_word r P Pw (b:bool) q s g :
 let p:=2*Pw+3 in let q1:=if b then q else q-1 in
 rOK r -> 128<=P -> p<=P -> 66<=q -> q+p<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 (BQ (q1+p)<=Z.of_N (g-bneed p)<=64*p4 P)%Z ->
 (if b then margin r (p4 P) KE 0 q 3 s else margin r (p4 P) KV 0 q 3 s) ->
 exists a,vitemV s (Bword Pw g)=Some a /\
  margin r (p4 P) K1 1 (q1+p+2) (rN (g-bneed p)) a.
Proof.
 intros p q1 R0 L J Q U Rm Sc G Gp H.
 pose proof (big_price _ L) as X.
 assert (P1:1<=p<=P) by (unfold p in *;lia).
 destruct b.
 - destruct (frozen_e r _ 0 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_from r P 1 q 0 a p R0 L P1 ltac:(lia) U ltac:(left;reflexivity) Next) as (d & V & Last).
   destruct (end_false r _ 1 (q+p) d (g-bneed p)%N R0 X ltac:(lia) Gp Last) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - destruct (frozen_v r _ 0 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next. fold q1 in Next.
   destruct (units_from r P 1 q1 4 a p R0 L P1 ltac:(unfold q1;lia) ltac:(unfold q1;lia) ltac:(right;reflexivity) Next) as (d & V & Last).
   destruct (end_false r _ 1 (q1+p) d (g-bneed p)%N R0 X ltac:(unfold q1;lia) Gp Last) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.
End lin3f14_frozen.

Module lin3f23_read.
Import lin3b1_jump lin3e20_zone lin3e51_wakef lin3e105_skel lin3e714_reserve lin3e714_train lin3e131_foldw lin3e731_render lin3e136_foldv
 lin3e111_marg lin3e123_tg lin3e107_skel lin3f10_guard lin3f14_frozen lin3e714_step lin3e707_cost lin3e35_hcr lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX vmk vend vfrzW frz1F p4 BQ.
Lemma lift_any r X a k h q b s :
 rOK r -> (0<=X)%Z -> a+35+Z.to_nat (r-536870912)<=q ->
 margin r X k h q b s -> margin (r+1) (p4 a) k h q b s.
Proof. intros (R0 & _). exact (lin3xs6_rel.liftF_any r X a k h q b s R0). Qed.
Lemma frozen_one r X h q p s g :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> margin r X KE h q 1 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\
  margin r X KE (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R0 A Q L U G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kfrzX (KE,h,q,1)=Some (KE,flipH h,(if Nat.eqb h 1 then S q else q),0)) by reflexivity.
 destruct (vfrzX_mg KE Hd q I p g m ltac:(lia) M B L G
   (kfrzX_law _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - eapply vfrzX_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold rOK,keep,frzM,frzroom in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma upper_room P q :
 let p:=2*P+3 in 128<=P -> q<=limit (2*P+1) ->
 (BQ q<=Z.of_N (6*LpN p))%Z /\ (Z.of_N (6*LpN p)+40<=32*p4 (2*P+4))%Z /\
 (BQ q<=p4 (2*P+4))%Z.
Proof.
 intros p L Q. pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 pose proof (pow4_L p) as E. rewrite <-p4_eq in E.
 replace (S p) with (2*P+4) in E by (unfold p;lia).
 pose proof (big_price (2*P+1) ltac:(lia)) as F.
 replace (2*P+4) with (S (S (S (2*P+1)))) in * by lia. rewrite !p4S' in *.
 rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia.
Qed.
Theorem large_word r X P q s G g :
 let p:=2*P+3 in let Y:=p4 (Pnx P) in
 rOK r -> rOK (r+2) -> (0<=X)%Z -> 128<=P -> Z.to_nat (r-536870911)+(2*P+39)<=q -> q+p+1<=limit (2*P+1) ->
 (BQ q<=Z.of_N G<=64*p4 (2*P+4))%Z -> rN G=1 ->
 bchk p g=true -> (BQ (S q+p)<=Z.of_N (g-bneed p)<=64*Y)%Z ->
 margin r X KE 0 q 3 s ->
 exists a b,vmk s G=Some a /\ vitemV a (Bword P g)=Some b /\
  margin (r+2) Y K1 1 (q+p+3) (rN (g-bneed p)) b.
Proof.
 intros p Y R0 R2 X0 L Q U [Gl Gu] Gr Chk Gp H.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 destruct (upper_room P (S q) L ltac:(unfold p in U;lia)) as (Rm & Sc & Bq).
 fold p in Rm,Sc.
 pose proof (big_price (2*P+4) ltac:(lia)) as X1.
 assert (Bq0:(BQ q<=p4 (2*P+4))%Z) by (exact (proj2 (proj2 (upper_room P q L ltac:(unfold p in U;lia))))).
 pose proof (lift_any r X (2*P+4) KE 0 q 3 s R0 X0 ltac:(lia) H) as H1.
 destruct (bank_marker (r+1) _ KE 0 q 3 s G ltac:(unfold rOK in R1;lia) Bq0 X1 ltac:(lia)
   ltac:(discriminate) H1 Gl Gu) as (a & Mk & H2).
 rewrite Gr in H2.
 destruct (frozen_one (r+1) _ 0 (S q) p a g R1 X1 ltac:(lia) Rm Sc Chk H2) as (c & Eq & Pw' & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 assert (Lm:limit (2*P+1)<=limit (2*P+4)) by (unfold limit;apply Nat.pow_le_mono_l;lia).
 assert (Lim:S q+p<=limit (2*P+4)) by lia.
 destruct (units_from (r+1) (2*P+4) 1 (S q) 0 c p R1 ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
   ltac:(left;reflexivity) Next) as (d & V & Last).
 pose proof (lift_any (r+1) (p4 (2*P+4)) (Pnx P) KE 1 (S q+p) 2 d R1 ltac:(lia) ltac:(unfold Pnx,p;lia) Last) as Last2.
 replace (r+1+1)%Z with (r+2)%Z in Last2 by lia.
 destruct (end_false (r+2)%Z _ 1 (S q+p) d (g-bneed p)%N R2 (big_price (Pnx P) ltac:(unfold Pnx;lia))
   ltac:(lia) Gp Last2) as (y & O & End).
 exists a,y. split;[exact Mk|]. split.
 - cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - replace (q+p+3) with (S q+p+2) by lia. exact End.
Qed.
End lin3f23_read.

Module lin3f15_lift.
Import lin3b1_jump lin3e51_wakef lin3e105_skel lin3e714_reserve lin3e714_train lin3e131_foldw lin3e731_render lin3e136_foldv lin3e111_marg
 lin3f10_guard lin3f14_frozen lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX vmk vend vfrzW frz1F p4 BQ.
Theorem frozen_lift r P Y Pw (b:bool) q s g :
 let p:=2*Pw+3 in let q1:=if b then q else q-1 in
 rOK r -> rOK (r+1) -> 128<=P -> p<=P -> 66<=q -> q+p<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q1+p)) ->
 (BQ (q1+p)<=Z.of_N (g-bneed p)<=64*Y)%Z ->
 (if b then margin r (p4 P) KE 0 q 3 s else margin r (p4 P) KV 0 q 3 s) ->
 exists a,vitemV s (Bword Pw g)=Some a /\
  margin (r+1) Y K1 1 (q1+p+2) (rN (g-bneed p)) a.
Proof.
 intros p q1 R0 R1 L J Q U Rm Sc G Y0 Lf Gp H.
 pose proof (big_price _ L) as X.
 assert (P1:1<=p<=P) by (unfold p in *;lia).
 assert (X0:(0<=p4 P)%Z) by lia.
 assert (Rp:(1<=r)%Z) by (unfold rOK in R0;lia).
 destruct b.
 - destruct (frozen_e r _ 0 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_from r P 1 q 0 a p R0 L P1 ltac:(lia) U ltac:(left;reflexivity) Next) as (d & V & Last).
   pose proof (lift_reserve r _ Y _ _ _ _ _ Rp X0 ltac:(lia) Lf Last) as Last2.
   destruct (end_false (r+1)%Z _ 1 (q+p) d (g-bneed p)%N R1 Y0 ltac:(lia) Gp Last2) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - destruct (frozen_v r _ 0 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next. fold q1 in Next.
   destruct (units_from r P 1 q1 4 a p R0 L P1 ltac:(unfold q1;lia) ltac:(unfold q1;lia) ltac:(right;reflexivity) Next) as (d & V & Last).
   pose proof (lift_reserve r _ Y _ _ _ _ _ Rp X0 ltac:(lia) Lf Last) as Last2.
   destruct (end_false (r+1)%Z _ 1 (q1+p) d (g-bneed p)%N R1 Y0 ltac:(unfold q1;lia) Gp Last2) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.
End lin3f15_lift.

Module lin3v16_word.
Import lin3b1_jump lin3e51_wakef lin3e105_skel lin3e714_reserve lin3e714_train lin3e131_foldw lin3e731_render lin3e136_foldv lin3e111_marg
 lin3f10_guard lin3f14_frozen lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX vmk vend vfrzW frz1F p4 BQ.
Theorem frozen_dead r P Pw (b:bool) q s g :
 let p:=2*Pw+3 in
 rOK r -> 128<=P -> p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 (BQ (q+p)<=Z.of_N (g-bneed p))%Z -> (BQ (q+p+1)<=Z.of_N (g-bneed p)<=64*p4 P)%Z ->
 (if b then margin r (p4 P) KE 1 q 3 s else margin r (p4 P) KV 1 q 3 s) ->
 exists a,vitemV s (Bword Pw g)=Some a /\
  margin r (p4 P) K1 0 (q+p+(if b then 3 else 2)) (rN (g-bneed p)) a.
Proof.
 intros p R0 L J Q U Rm Sc G Gq Gp H.
 pose proof (big_price _ L) as X.
 assert (P1:1<=p<=P) by (unfold p in *;lia).
 destruct b.
 - destruct (frozen_e r _ 1 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_from r P 0 (S q) 0 a p R0 L P1 ltac:(lia) ltac:(lia) ltac:(left;reflexivity) Next) as (d & V & Last).
   destruct (end_false r _ 0 (S q+p) d (g-bneed p)%N R0 X ltac:(lia)
     ltac:(replace (S q+p) with (q+p+1) by lia;exact Gp) Last) as (y & O & End).
   exists y. split;[|replace (q+p+3) with (S q+p+2) by lia;exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - destruct (frozen_v r _ 1 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_from r P 0 q 4 a p R0 L P1 ltac:(lia) ltac:(lia) ltac:(right;reflexivity) Next) as (d & V & Last).
   destruct (end_false r _ 0 (q+p) d (g-bneed p)%N R0 X ltac:(lia)
     ltac:(split;[exact Gq|exact (proj2 Gp)]) Last) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.
End lin3v16_word.
