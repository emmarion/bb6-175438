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
Import lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e714_reserve lin3e714_train lin3e734_hold
 lin3e111_marg lin3f10_guard lin3e93_sweep lin3e126_foldz lin3e131_tgw lin3e714_step.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 BQ.
Definition end_false r X h q s g (R:rOK r) := end_KE r X h q s g (proj1 R).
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
 exists a,BRead s Pw g a /\ margin r' Y K1 (1-h) (q1+p+2) (rN (g-bneed p)) a.
Proof.
 intros p q1 H1 R0 L J Q U Rm Sc G Lf Gp H. pose proof (big_price _ L) as X.
 assert (T:exists a, frozen_contact s p p g (bneed p) a /\ margin r (p4 P) KE (1-h) q1 4 a).
 { destruct e.
   - exact (frozen_any r _ lin3e131_frzt1.FromE h q c p s g _ (proj1 R0) X ltac:(lia) (proj2 H) Rm Sc (charge_long p g G) (fun _ _ => I)).
   - refine (frozen_any r _ lin3e131_frzt1.FromV3 h q 3 p s g _ (proj1 R0) X ltac:(lia) H Rm _ (charge_long p g G) _).
     + change (Z.of_N (6*LpN p)+0<=64*p4 P)%Z. lia.
     + unfold bokP. cbn [lin3e131_frzt1.accepts]. lia. }
 destruct T as (a & Eq & Next).
 destruct (pay_train r P KE (1-h) q1 4 a p (proj1 R0) L ltac:(discriminate) ltac:(unfold p in *;lia)
     ltac:(unfold q1;destruct e;lia) (N2Z.is_nonneg _) Next) as (d & V & Last).
 destruct (lifted_ok _ _ _ _ _ _ _ _ _ R0 L Lf Last) as (Y0 & R1 & Last2).
 destruct (end_false r' Y (1-h) (q1+p) d (g-bneed p)%N (conj R1 (Z.le_refl _)) Y0 ltac:(unfold q1;destruct e;lia) Gp Last2) as (y & O & End).
 exists y. exact (conj (finish_contact _ _ _ _ _ _ _ _ Eq V O) End).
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
 before_word s (fun r => fzB p ([S0]^^(Nfz p+g) *> r)) (length (fzBL p (Nfz p+g)))
   (fbehind p g) (length (fbL p g)) a.
Lemma wake_join s p g a st :
 wakes s p g a -> vobj a (OT (dtsN p) (N.of_nat g))=Some st ->
 StepOKC s (fun r => fzB p ([S0]^^(Nfz p+g) *> r)) (length (fzBL p (Nfz p+g))) st.
Proof.
 intros W E. refine (finish_word _ _ _ _ _ _ _ W _).
 pose proof (lin3f79_base.vobj_ok _ _ _ E) as Run.
 cbn [objsV olen1] in Run. rewrite dts_dtsN,Nat2N.id in Run.
 rewrite fbL_len. exact Run.
Qed.
(* A register on KE in front of a frozen word p+1, woken by it: the head digit flips (hh=1 moves the marker by one), the margin stays, and both runs
   (behind the plain word and behind the word of the V kind) lead there. *)
Import lin3r_round lin3k_phi lin3s3_vdesc lin3b1_jump lin3e105_skel lin3e240_wake lin3e249_count lin3e740_train lin3e741_wake lin3f44_endv lin3e131_tgw lin3e131_frzt1 lin3e734_hold.
Theorem woken r P hh y b p s : (1<=r)%Z -> trainRoom P y p -> hh<=1 -> margin r (p4 P) KE hh y b s ->
 exists a,margin r (p4 P) KE (1-hh) (y+hh) 4 a /\ (forall g,wakes s (S p) g a) /\ (forall YY g,Tp :: T1 :: YY = XV (S p) (2*Lp (S p)-1) -> wakesV s (S p) YY g a).
Proof.
 intros R1 Room Hh H. pose proof (wake_space _ _ _ Room) as [L0 U0]. destruct Room as (L & D & Q & U).
 pose proof (big_price P ltac:(lia)) as Big.
 change (Z.of_N (6*LpN (S p))<=16*p4 P)%Z in U0.
 change (lin3e111_marg.BQ y<=Z.of_N (6*LpN (S p)))%Z in L0.
 rewrite room_Z in L0,U0.
 destruct (contact_margin r _ FromE hh y b s (6*Lp (S p)) 4 R1 Big Q H L0
   ltac:(cbn [sourceK isV];lia) ltac:(rewrite <-room_Z;apply ordinary_residue;intros;exact I))
   as (a & E & M).
 destruct E as (Hd & q & I & m & -> & -> & A & J & C & V & B & G).
 eexists. split;[exact M|].
 assert (Step:wake_step Hd q I (S p) (reaction FromE Hd q I (Z.of_nat (6*Lp (S p))))).
 { intros obj beh T. exact (impact_lands FromE Hd q I m _ obj beh A C V B G T). }
 split.
 - intro g. exact (wake_plain (S p) Hd q I g _ ltac:(lia) Step).
 - intros Y g EY. exact (wake_V (S p) Y Hd q I g _ ltac:(lia) EY Step).
Qed.
Lemma room_up P y p : trainRoom P y p -> y+p+5<=limit P.
Proof. intros (L & D & Q & U). unfold limit in *. pose proof (Nat.pow_le_mono_l (4*p+16) (4*P+16) 2 ltac:(lia)). lia. Qed.
End lin3f39_wake.

Module lin3v07_marg.
(* A K1 register at either even residue wakes the word. The same
   first contact is used for an ordinary word and on a ladder. *)
Import lin3b1_jump lin3e17_val lin3e51_wakef lin3e82_word lin3e93_sweep lin3e105_skel lin3e107_sweep lin3e107_cfold lin3e111_marg lin3e126_foldz
 lin3e714_reserve lin3e714_train lin3f10_guard lin3f14_frozen.
Local Opaque p4 vend.
Local Transparent BQ vtrain.
Import lin3e131_frzt1 lin3e131_tgw lin3e734_hold.
Theorem short_word r P p h q c s g :
 rOK r -> 128<=P -> 3<=p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN (p-1)))%Z -> (Z.of_N (6*LpN (p-1))+40<=32*p4 P)%Z -> bchkG p g=true ->
 (BQ (q+p)<=Z.of_N (g-bneedG p)<=64*p4 P)%Z ->
 c=0 \/ c=2 \/ c=4 -> margin r (p4 P) K1 h q c s ->
 exists a,reads_word s p g a /\ margin r (p4 P) K1 h (q+p+2) (rN (g-bneedG p)) a.
Proof.
 intros R0 L J Q U Rm Sc G Gp Cc H.
 pose proof (big_price _ L) as X.
 destruct (frozen_any r _ FromEven h q c p s g _ (proj1 R0) X ltac:(lia) H Rm Sc (charge_G p g G)
   ltac:(unfold bokP;cbn [accepts];lia)) as (a & Eq & Next).
 destruct (pay_train r P KE h (S q) 1 a (p-1) (proj1 R0) L ltac:(discriminate) ltac:(lia) ltac:(lia) (N2Z.is_nonneg _) Next) as (d & V & Last).
 replace (S q+(p-1)) with (q+p) in Last by lia.
 destruct (end_false r _ h (q+p) d (g-bneedG p)%N R0 X ltac:(lia) Gp Last) as (y & O & End).
 exists y. exact (conj (finish_contact _ _ _ _ _ _ _ _ Eq V O) End).
Qed.
End lin3v07_marg.
