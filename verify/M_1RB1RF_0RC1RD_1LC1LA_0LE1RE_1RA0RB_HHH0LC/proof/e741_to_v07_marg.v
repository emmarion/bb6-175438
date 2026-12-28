(* 4 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import e0_to_e0_fastphi e111_conv_to_int e126_to_e402_gate e131_to_f79_base e133_to_e240_wake e134_to_i06_rear e15_to_e17_bval e17_to_e54_endl
 e242_to_f44_endv e270_to_e615_leaf e35_to_e702_origin e445_to_i49_final e478_to_e478_gen e51_to_e107_sweep e53_to_e231_rear e54_to_e90_res e84_to_e734_frozen
 e93_to_e191_boundary e98_frz0_to_wake f10_to_f10_stage r2_to_r6_sym v07_to_xw2_touch.
From L3 Require lin3e131_tgw.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3f14_frozen.
Import lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e714_reserve lin3e714_train lin3e131_foldw lin3e731_render lin3e136_foldv
 lin3e111_marg lin3f10_guard lin3e93_sweep lin3e126_foldz lin3e131_tgw lin3e714_step lin3e734_hold.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 BQ.
Definition end_false r X h q s g (R:rOK r) := end_KE r X h q s g (proj1 R).
(* from KE at residue 1 or 3 *)
Lemma frozen_e r X h q p s g c : c=1 \/ c=3 -> rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> margin r X KE h q c s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\ margin r X KE (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros Cc (R & _) A Q L U G F. destruct (frozen_any r X KE h q c p s g (KE,flipH h,(if Nat.eqb h 1 then S q else q),0) R A Q F L U G ltac:(destruct Cc;subst c;reflexivity)) as (a & E & H).
 destruct s as [[[j Hd] v] I]. destruct F as ((-> & _) & _). exists a. exact (conj E (conj eq_refl (conj eq_refl H))).
Qed.
Lemma frozen_v r X h q p s g : rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> margin r X KV h q 3 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\ margin r X KE (flipH h) (if Nat.eqb h 1 then q else q-1) 4 a.
Proof.
 intros (R & _) A Q L U G F. destruct (open_any _ _ _ _ _ _ _ R A (or_introl Q) F) as (Hd & I & m & -> & Len & J & Fi & M & B & D). assert (Y:bres I=3) by (unfold bokP in J;lia).
 destruct (frzv3F_mg Hd q I p m ltac:(lia) M B L ltac:(lia)) as (a & E & H & Z0). exists a. unfold vfrzW,pW,bnW,isW. rewrite Y,G. cbn [Nat.eqb orb].
 repeat (split;[first [exact E|reflexivity]|]). split;[pose proof (frzv3F_sk _ _ _ _ _ E ltac:(lia)) as T;rewrite Len in T;exact T|shut H].
Qed.
(* the margin behind the train: as it is, or raised by one to another scale *)
Definition lifted r P (r' Y:Z) w := (r'=r /\ Y=p4 P) \/ (r'=(r+1)%Z /\ (64<=Y)%Z /\ lin3xs6_rel.liftR r Y w).
Lemma lifted_ok r P r' Y w k h b s : rOK r -> 128<=P -> lifted r P r' Y w -> margin r (p4 P) k h w b s -> (64<=Y)%Z /\ (1<=r')%Z /\ margin r' Y k h w b s.
Proof.
 intros (R & _) L [(-> & ->)|(-> & A & U)] F;pose proof (big_price P L) as B;[auto|]. split;[exact A|]. split;[lia|]. exact (lift_reserve r (p4 P) Y k h w b s R ltac:(lia) ltac:(lia) U F).
Qed.
(* a frozen word of size 2 Pw + 3 read from KE (residue 1 or 3) or from KV (residue 3), head digit h *)
Theorem frozen_E r P Pw (e:bool) h q c s g r' Y : let p:=2*Pw+3 in let q1:=if e then q+h else q+h-1 in
 h<=1 -> rOK r -> 128<=P -> p<=P -> 65<=q -> q1+p<=limit P -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 lifted r P r' Y (q1+p) -> (BQ (q1+p)<=Z.of_N (g-bneed p)<=64*Y)%Z ->
 (if e then (c=1 \/ c=3) /\ margin r (p4 P) KE h q c s else margin r (p4 P) KV h q 3 s) ->
 exists a,vitemV s (Bword Pw g)=Some a /\ margin r' Y K1 (1-h) (q1+p+2) (rN (g-bneed p)) a.
Proof.
 intros p q1 H1 R0 L J Q U Rm Sc G Lf Gp H. pose proof (big_price _ L) as X.
 assert (T:exists a c1,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\ (c1=0 \/ c1=4) /\ margin r (p4 P) KE (1-h) q1 c1 a).
 { destruct e.
   - destruct H as (Cc & H). destruct (frozen_e r _ h q p s g c Cc R0 X ltac:(lia) Rm Sc G H) as (a & A1 & A2 & A3 & M). exists a,0. repeat (split;[first [assumption|left;reflexivity]|]).
     unfold q1. destruct h as [|[|h]];[| |lia];cbn [flipH Nat.eqb Nat.sub] in *;[rewrite Nat.add_0_r|rewrite Nat.add_1_r];exact M.
   - destruct (frozen_v r _ h q p s g R0 X ltac:(lia) Rm Sc G H) as (a & A1 & A2 & A3 & M). exists a,4. repeat (split;[first [assumption|right;reflexivity]|]).
     unfold q1. destruct h as [|[|h]];[| |lia];cbn [flipH Nat.eqb Nat.sub] in *;[rewrite Nat.add_0_r|rewrite Nat.add_sub];exact M. }
 destruct T as (a & c1 & Eq & Pw' & Bw & C1 & Next).
 destruct (pay_train r P KE (1-h) q1 c1 a p (proj1 R0) L ltac:(discriminate) ltac:(unfold p in *;lia) ltac:(unfold q1;destruct e;lia) ltac:(destruct C1;subst c1;exact (N2Z.is_nonneg _)) Next) as (d & V & Last).
 destruct (lifted_ok _ _ _ _ _ _ _ _ _ R0 L Lf Last) as (Y0 & R1 & Last2).
 destruct (end_false r' Y (1-h) (q1+p) d (g-bneed p)%N (conj R1 (Z.le_refl _)) Y0 ltac:(unfold q1;destruct e;lia) Gp Last2) as (y & O & End).
 exists y. split;[|exact End]. cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.
End lin3f14_frozen.

Module lin3e741_wake.
Import lin3r_rules lin3e35_hcr lin3e105_skel lin3e111_marg lin3e707_cost lin3e714_train lin3e740_train lin3e93_sweep.
Local Opaque p4 BQ.
Lemma wake_space P q p :
 trainRoom P q p -> (BQ q<=frzroom KE (S p)<=16*p4 P)%Z.
Proof.
 intros (L & D & Q & U).
 unfold frzroom. cbn [isV]. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L (S p)) as E. rewrite <-p4_eq,!p4S' in E.
 pose proof (small_cost p q L ltac:(unfold limit in U;lia)). pose proof (big_price p L).
 assert (M:(p4 (S (S p))<=p4 P)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 rewrite !p4S' in M. lia.
Qed.
End lin3e741_wake.

Module lin3f39_wake.
Import List lin3e51_sweepv lin3e107_sweep lin3r_rules lin3e17_val lin3e107_cfold lin3e714_reserve lin3e105_skel lin3e51_wakef lin3e93_frz lin3e98_frz0
 lin3e714_train lin3e93_sweep.
Local Opaque p4.
Definition wakes s p g a :=
 forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep a W' G' /\
 cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS a W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
 n'+clS a W'+N.to_nat G'+length (fbL p g)=n+clS s W+N.to_nat G+length (fzBL p (Nfz p+g)).
Lemma wake_join s p g a st :
 wakes s p g a -> vobjX a (OT (dtsN p) (N.of_nat g))=Some st ->
 StepOKC s (fun r => fzB p ([S0]^^(Nfz p+g) *> r)) (length (fzBL p (Nfz p+g))) st.
Proof.
 intros Wk E W G Rp l n r.
 destruct (Wk W G Rp l n r) as (W1 & G1 & n1 & Rep1 & Run1 & Len1).
 destruct (lin3f79_base.vobjXC_ok _ _ _ E W1 G1 Rep1 l n1 r) as (W2 & G2 & n2 & Rep2 & Run2 & Len2).
 exists W2,G2,n2. split;[exact Rep2|]. split.
 - eapply evstep_trans;[exact Run1|].
   cbn [objsV] in Run2. rewrite dts_dtsN,Nat2N.id in Run2. exact Run2.
 - rewrite fbL_len in Len1. cbn [olen1] in Len2. rewrite Nat2N.id in Len2. lia.
Qed.
(* A register on KE in front of a frozen word p+1, woken by it: the head digit flips (hh=1 moves the marker by one), the margin stays, and both runs
   (behind the plain word and behind the word of the V kind) lead there. *)
Import lin3r_round lin3k_phi lin3s3_vdesc lin3b1_jump lin3e105_skel lin3e240_wake lin3e249_count lin3e740_train lin3e741_wake lin3f44_endv lin3v07_zero.
Theorem woken r P hh y b p s : (1<=r)%Z -> trainRoom P y p -> hh<=1 -> margin r (p4 P) KE hh y b s ->
 exists a,margin r (p4 P) KE (1-hh) (y+hh) 4 a /\ (forall g,wakes s (S p) g a) /\ (forall YY g,Tp :: T1 :: YY = XV (S p) (2*Lp (S p)-1) -> wakesV s (S p) YY g a).
Proof.
 intros R1 Room Hh H. pose proof (wake_space _ _ _ Room) as [L0 U0]. destruct Room as (L & D & Q & U).
 pose proof (big_price P ltac:(lia)) as Big.
 change (Z.of_N (6*LpN (S p))<=16*p4 P)%Z in U0.
 assert (C:forall I, bokP b (bres I) -> bokP 4 (bres (-2*I-Z.of_N (6*LpN (S p))))).
 { intros I _. unfold bokP,bres. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia. }
 destruct (contact_margin r _ hh y b s (6*LpN (S p)) 4 R1 Big Q L0 ltac:(lia) H C)
   as (a & E & M).
 exists a. split;[exact M|]. destruct s as [[[k Hd] q] I]. destruct k;try discriminate E.
 split.
 - intro g. exact (wake_plain (S p) Hd q I g a ltac:(lia) E).
 - intros Y g EY. exact (wake_V (S p) Y Hd q I g a ltac:(lia) EY E).
Qed.
Lemma room_up P y p : trainRoom P y p -> y+p+5<=limit P.
Proof. intros (L & D & Q & U). unfold limit in *. pose proof (Nat.pow_le_mono_l (4*p+16) (4*P+16) 2 ltac:(lia)). lia. Qed.
End lin3f39_wake.

Module lin3v07_marg.
(* A K1 register at either even residue wakes the word. The same
   first contact is used for an ordinary word and on a ladder. *)
Import lin3b1_jump lin3e17_val lin3e51_wakef lin3e82_word lin3e93_sweep lin3e105_skel lin3e107_sweep lin3e107_cfold lin3e111_marg lin3e126_foldz
 lin3e131_foldw lin3e714_reserve lin3e714_train lin3f10_guard lin3f14_frozen.
Local Opaque p4 vend.
Local Transparent BQ vtrain.
Lemma mk2_bound q : 2<=q ->
 (0<=mk2Z (2*Z.of_nat q) (Z.of_nat q) /\ 0<=mk2Z (2*Z.of_nat q+1) (Z.of_nat q) /\
  4*(mk2Z (2*Z.of_nat q) (Z.of_nat q)+1)+32*Z.of_nat q+46<=BQ q /\
  4*(mk2Z (2*Z.of_nat q+1) (Z.of_nat q)+1)+32*Z.of_nat q+46<=BQ q)%Z.
Proof.
 intro H. unfold BQ. cbv zeta. polys q.
 set (z:=Z.of_nat q) in *.
 set (a:=(z*z)%Z). set (b:=(a*z)%Z). set (c:=(b*z)%Z).
 assert (A:(2*z<=a)%Z) by (unfold a;nia). assert (B:(2*a<=b)%Z) by (unfold b;nia).
 assert (C:(2*b<=c)%Z) by (unfold c;nia).
 assert (M:(64*c<=mvnZ (2*z) z)%Z).
 { replace (mvnZ (2*z) z) with (64*c+192*b+240*a+148*z+34)%Z
     by (unfold mvnZ,c,b,a;ring). lia. }
 assert (E1:(mk2Z (2*z) z=32*b+120*a+204*z+184)%Z) by (unfold mk2Z,b,a;ring).
 assert (E2:(mk2Z (2*z+1) z=32*b+152*a+296*z+290)%Z) by (unfold mk2Z,b,a;ring).
 rewrite E1,E2. repeat split;lia.
Qed.
Lemma wake_mg Hd q Iv room0 m :
 2<=q -> Mg (K1,Hd,q,Iv) m -> (BQ q<=m)%Z -> (BQ q<=Z.of_N room0)%Z ->
 exists s',wakeF Hd q Iv room0=Some s' /\
  (Mg s' (4*m-Z.of_N room0-40) /\ zl s'=4*zl (K1,Hd,q,Iv))%Z.
Proof.
 intros Hq HM Hm Hh.
 destruct (mk2_bound q Hq) as (V1 & V3 & V2 & V4).
 pose proof (p4S' q) as PS.
 unfold wakeF. unfold lval. generalize dependent (Z.of_N room0). intros room Hh.
 generalize dependent (mk2Z (2*Z.of_nat q) (Z.of_nat q)).
 generalize dependent (mk2Z (2*Z.of_nat q+1) (Z.of_nat q)). intros v2 V3 V4 v1 V1 V2.
 generalize dependent (BQ q). intros bq Hm Hh V4 V2.
 destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in HM;[| |contradiction].
 - cbn [hv]. destruct HM as [HM|HM];fin_mg2.
 - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]];[| |lia];fin_mg2.
Qed.

(* Since I' = 4*I+5-room, the outgoing residue is room-1 modulo four.
   This holds even when the room has residue zero. *)
Lemma wake_fit Hd q I room a :
  length Hd<=1 -> wakeF Hd q I room=Some a ->
  fits a (KE,length Hd,S q,rN (room+3)).
Proof.
  intros H E. unfold wakeF in E.
  destruct Hd as [|hd [|hd2 Hd]]; cbn [length] in *; [| |lia];
    ifs E; apply Some_inj in E; subst a; unfold fits; cbn [length];
    repeat split; try reflexivity; unfold bokP,bres,rN; lia.
Qed.
Local Opaque BQ.
Lemma wake_margin r X h q c s room :
  (1<=r)%Z -> (64<=X)%Z -> 64<=q ->
  (BQ q<=Z.of_N room)%Z -> (Z.of_N room+40<=32*X)%Z ->
  c=0 \/ c=2 \/ c=4 -> margin r X K1 h q c s ->
  exists a, wakeK s room=Some a /\ margin r X KE h (S q) (rN (room+3)) a.
Proof.
  intros R A Q L U C F.
  destruct (open_any _ _ _ _ _ _ _ R A (or_introl Q) F)
    as (Hd & I & m & -> & <- & J & _ & M & B & D).
  assert (Even:Nat.even (bres I)=true).
  { unfold bokP in J. destruct (bres I) as [|[|[|[|b]]]]; try reflexivity; exfalso; lia. }
  destruct (wake_mg Hd q I room m ltac:(lia) M B L) as (a & E & H & T).
  exists a. split; [unfold wakeK; rewrite Even; exact E|]. split.
  - refine (wake_fit _ _ _ _ _ _ E).
    destruct Hd as [|d [|t Hd]]; cbn [Mg length] in *; tauto || lia.
  - shut H.
Qed.
Lemma wake_six p : rN (6*LpN p+3)=1.
Proof. unfold rN. rewrite N.Div0.add_mod,N.Div0.mul_mod,LpN_m4. reflexivity. Qed.
Definition vshort (s:sst) (p:nat) (g:N) : option sst :=
 match vfrzE s p g with
 | Some u => match vtrain u (dtsN (p-1)) with
             | Some v => vend v false (g-bneedG p)
             | None => None end
 | None => None end.
Theorem short_word r P p h q c s g :
 rOK r -> 128<=P -> 3<=p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN (p-1)))%Z -> (Z.of_N (6*LpN (p-1))+40<=32*p4 P)%Z -> bchkG p g=true ->
 (BQ (q+p)<=Z.of_N (g-bneedG p)<=64*p4 P)%Z ->
 c=0 \/ c=2 \/ c=4 -> margin r (p4 P) K1 h q c s ->
 exists a,vshort s p g=Some a /\ margin r (p4 P) K1 h (q+p+2) (rN (g-bneedG p)) a.
Proof.
 intros R0 L J Q U Rm Sc G Gp Cc H.
 pose proof (big_price _ L) as X.
 destruct (wake_margin r _ h q c s _ (proj1 R0) X ltac:(lia) Rm Sc Cc H) as (a & Eq & Next).
 rewrite wake_six in Next.
 destruct (pay_train r P KE h (S q) 1 a (p-1) (proj1 R0) L ltac:(discriminate) ltac:(lia) ltac:(lia) (N2Z.is_nonneg _) Next) as (d & V & Last).
 replace (S q+(p-1)) with (q+p) in Last by lia.
 destruct (end_false r _ h (q+p) d (g-bneedG p)%N R0 X ltac:(lia) Gp Last) as (y & O & End).
 exists y. split;[|exact End]. unfold vshort,vfrzE. rewrite G,Eq,V. exact O.
Qed.
Import lin3f79_base lin3f79_pot.
Lemma vshort_okL s p g a : vshort s p g=Some a ->
 StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 unfold vshort. destruct (vfrzE s p g) as [u|] eqn:E1;[|discriminate]. destruct (vtrain u (dtsN (p-1))) as [v|] eqn:E2;[|discriminate]. intro H.
 exact (frozen_okL s p (p-1) g _ u v a (vfrzE_ok s p g u E1) (fun W G=>vfrzE_law s p g u W G E1) E2 H).
Qed.
End lin3v07_marg.
