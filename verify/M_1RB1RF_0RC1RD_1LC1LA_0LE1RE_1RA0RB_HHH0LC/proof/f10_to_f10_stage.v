(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e0_to_e0_fastphi e107_to_e472_return e111_conv_to_int e126_to_e402_gate e134_to_i06_rear e15_to_e17_bval e331_to_e709_stage
 e478_to_e478_gen.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3f10_guard.
Import lin3e105_skel lin3e111_marg lin3e35_kap lin3e707_train lin3e714_reserve lin3e714_step lin3e93_sweep.
Local Open Scope Z_scope.
Definition rOK r := 1<=r<=r.
Lemma bounds_r r X k h q b s :
 rOK r -> 64<=X -> (64<=q)%nat -> margin r X k h q b s ->
 exists m,Mg s m /\ BQ q<=m /\ lin3xs6_rel.dn r*zl s<=lin3xs6_rel.nu r*(m-keep k X).
Proof. intros (R0 & _) A Q. exact (lin3xs6_rel.boundsF r X k h q b s R0 A (or_introl Q)). Qed.
Definition marker_r r X k h q b s g (R:rOK r) := marker_any r X k h q b s g (proj1 R).
Theorem end_r r X k h q s g k' h' q' :
 rOK r -> 64<=X -> (64<=q)%nat -> k<>KV -> margin r X k h q 2 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 kend (k,h,q,2%nat) true (rN g)=Some (k',h',q',rN g) ->
 exists d,vend s true g=Some d /\ margin r X k' h' q' (rN g) d.
Proof. intros (R & _) A Q K F L U E. exact (end_any r X k h q s true g _ R A Q K F (conj L U) E). Qed.
Theorem unwrap_r r X h q s g :
 rOK r -> 64<=X -> (64<=q)%nat -> margin r X KV h q 1 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\
 margin r X K1 (flipH h) (if Nat.eqb h 1 then q else q-1)%nat (4+rN g mod 2) d.
Proof.
 intros R0 A Q F L U.
 destruct (open_any _ _ _ _ _ _ _ (proj1 R0) A (or_introl Q) F) as (Hd & I & m & -> & _ & R & Fi & M & B & C).
 assert (J:bres I=1%nat) by (unfold bokP in R;lia).
 destruct (vmk_mgR KV Hd q I g m ltac:(lia) M B
    ltac:(rewrite J;exact L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact Fi|reflexivity].
 - eexists. split;[exact H|].
   rewrite J in D |- *. change (2*zl d=1*zl (KV,Hd,q,I)) in D.
   change (lin3xs6_rel.dn r*zl (KV,Hd,q,I)<=lin3xs6_rel.nu r*(m-256*X)) in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m/2-Z.of_N g-4-32*X)).
   destruct R0 as (R0 & _). lin3xs6_rel.resc.
Qed.
Definition snugR r k := margin r (p4 (PK k)).
Lemma snug_r k j h q b s : snug k j h q b s -> snugR 8 k j h q b s.
Proof. apply margin_start. Qed.
Lemma snugR_mono r r' k j h q b s :
 1<=r<=r' -> snugR r k j h q b s -> snugR r' k j h q b s.
Proof. exact (lin3xs6_rel.marginF_mono r r' (p4 (PK k)) j h q b s). Qed.
End lin3f10_guard.

Module lin3f43_vend.
Import lin3e714_reserve lin3e126_foldz lin3e111_marg lin3e82_word lin3e105_skel lin3f10_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma mde_bound q : (4*(mdeZ (Z.of_nat q)+1)+32*Z.of_nat q+76<=BQ q)%Z.
Proof.
 unfold BQ,mdeZ. cbv zeta. polys q. unfold mfZ in *. nia.
Qed.
Local Opaque BQ.
Lemma bres_end V g : (exists j,(V=4*j-Z.of_N g)%Z) -> bres V=rN g.
Proof.
 intros (j & ->). destruct (bres_spec (4*j-Z.of_N g)) as (d & D & L).
 unfold rN. pose proof (N.mod_lt g 4 ltac:(lia)). pose proof (N.div_mod g 4 ltac:(lia)). lia.
Qed.
Ltac iftrue := match goal with |- context[if ?c then _ else _] =>
  let H:=fresh in assert (H:c=true) by (rewrite ?andb_true_iff,?Z.leb_le,?Z.ltb_lt;lia);rewrite H;clear H end.
Ltac iffalse := match goal with |- context[if ?c then _ else _] =>
  let H:=fresh in assert (H:c=false) by (apply Z.leb_gt;lia);rewrite H;clear H end.
Lemma vend_e2 r X h q b s g :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X KE h q b s ->
 exists a h' q',vendV s g=Some a /\ margin r X KE h' q' (rN g) a /\ q+1<=q'<=q+2.
Proof.
 intros R0 A Q [L U] F. pose proof R0 as [R1 _].
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 destruct F as (-> & Len & -> & _).
 pose proof (mde_bound q) as MB. assert (ME:(0<=mdeZ (Z.of_nat q))%Z) by (unfold mdeZ;nia). pose proof (bres_lt I) as BL.
 assert (RN:rN g<4) by (unfold rN;pose proof (N.mod_lt g 4 ltac:(lia));lia).
 unfold keep in D. cbn [isV zl] in D.
 destruct Hd as [|hd [|i l]];cbn [Mg] in M.
 - cbn [vendV]. unfold lval. cbn [hv].
   destruct M as [M|M].
   + iftrue. iftrue. eexists. exists 1,(1+q). split;[reflexivity|]. split;[|lia].
     split.
     * cbn [fits length]. repeat split. unfold bokP. left. split;[exact RN|]. apply bres_end.
       exists (-2*I-4+4*p4 q)%Z. lia.
     * exists (8*m-Z.of_N g-16)%Z. cbn [Mg zl Z.of_nat]. change (1+q) with (S q). rewrite !p4S'.
       unfold keep. cbn [isV]. split;[split;lia|lin3xs6_rel.resc].
   + iftrue. iffalse. iftrue. eexists. exists 1,(1+q). split;[reflexivity|]. split;[|lia].
     split.
     * cbn [fits length]. repeat split. unfold bokP. left. split;[exact RN|]. apply bres_end.
       exists (-2*I-4+4*p4 q)%Z. lia.
     * exists (8*m-Z.of_N g-16)%Z. cbn [Mg zl Z.of_nat]. change (1+q) with (S q). rewrite !p4S'.
       unfold keep. cbn [isV]. split;[split;lia|lin3xs6_rel.resc].
 - destruct M as [Hh M].
   assert (Cases:hd=0 \/ hd=1) by lia. clear Hh.
   destruct Cases as [-> | ->];cbn [Z.of_nat Pos.of_succ_nat] in M;
   cbn [vendV];unfold lval;cbn [hv];rewrite p4S';cbn [Z.of_nat Pos.of_succ_nat];
   (iftrue;exists ((KE,[],2+q,(-8*I-16+32*p4 q-Z.of_N g)%Z):sst),0,(2+q);split;[reflexivity|];split;[|lia];
    split;
    [cbn [fits length];repeat split;unfold bokP;left;split;[exact RN|];apply bres_end;
     exists (-2*I-4+8*p4 q)%Z;lia
    |exists (8*m-Z.of_N g-16)%Z;cbn [Mg zl];change (2+q) with (S (S q));rewrite !p4S';
     unfold keep;cbn [isV];split;[|lin3xs6_rel.resc]]).
   + left. lia.
   + right. lia.
 - destruct M.
Qed.
End lin3f43_vend.

Module lin3i05_turn.
Import lin3e93_sweep lin3e105_skel lin3e111_marg lin3e714_reserve lin3e714_step lin3f10_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem turn_v r X h q s g :
 rOK r -> 64<=X -> (64<=q)%nat -> margin r X KV h q 3 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\ margin r X KE h q (rN g) d.
Proof.
 intros (R & _) A Q F L U. exact (turn_any r X h q 3 s g R A ltac:(lia) (or_introl Q) (or_intror eq_refl) F L ltac:(lia)).
Qed.
Local Open Scope nat_scope.
End lin3i05_turn.

Module lin3f10_train.
Import lin3e105_skel lin3e123_tg lin3e35_kap lin3e707_cost lin3e17_val lin3e707_token lin3e707_train lin3e714_train lin3f10_guard lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma broad_read_r r k j h q b s g :
 rOK r -> 3<=k -> 64<=q<=ceiling k -> j<>KV -> snugR r k j h q b s ->
 broad k g -> exists d,vmk s g=Some d /\ snugR r k j h (S q) (rN g) d.
Proof.
 intros R0 K (Q & U) J F (L & H).
 destruct (large_scale k K) as (A & B & C).
 apply (marker_r r) with (b:=b);try assumption;try lia.
 pose proof (small_cost (P0K k) q ltac:(lia) U).
 unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];lia.
Qed.
Theorem broad_train_r r k j h gs g :
 rOK r -> 3<=k -> j<>KV -> Forall (broad k) gs -> broad k g ->
 forall q b s,64<=q -> q+length gs+1<=ceiling k ->
 snugR r k j h q b s ->
 exists d,vtrain s (gs++[g])=Some d /\ snugR r k j h (q+length gs+1) (rN g) d.
Proof.
 intros R0 K J L G. induction L as [|x xs X L IH];intros q b s Q U F;cbn [length] in *.
 - destruct (broad_read_r r k j h q b s _ R0 K ltac:(lia) J F G) as (d & E & D).
   exists d. cbn [app vtrain]. rewrite E. replace (q+0+1) with (S q) by lia. auto.
 - destruct (broad_read_r r k j h q b s _ R0 K ltac:(lia) J F X) as (d & E & D).
   cbn [app vtrain]. rewrite E.
   replace (q+S (length xs)+1) with (S q+length xs+1) by lia.
   exact (IH (S q) _ _ ltac:(lia) ltac:(lia) D).
Qed.
Theorem units_read_r r k j h p :
 rOK r -> 3<=k -> j<>KV -> p<=PK k ->
 forall q s,64<=q -> snugR r k j h q 2 s ->
 exists d,vtrain s (dtsN p)=Some d /\ snugR r k j h (q+p) 2 d.
Proof. intros (R0 & _) K J P. pose proof (large_scale k K). exact (six_train r (PK k) j h p R0 ltac:(unfold PK;lia) J P). Qed.
End lin3f10_train.

Module lin3f10_body.
Import lin3e111_int lin3e0_fastphi lin3e35_kap lin3e17_val lin3e707_token lin3e707_train lin3e331_unit lin3e709_body lin3f10_guard lin3f10_train
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma six_series_r r k p j h js :
 rOK r -> 3<=k -> j<>KV -> Forall (fun i=>p+i<=PK k) js ->
 forall q s,64<=q -> snugR r k j h q 2 s ->
 exists d,vtrain s (map (fun i=>(6*LpF (p+i))%N) js)=Some d /\
 snugR r k j h (q+length js) 2 d.
Proof.
 intros R0 K J A. induction A as [|i js I F IH];intros q s Q H.
 - cbn [length]. rewrite Nat.add_0_r. exists s. auto.
 - destruct (lin3e714_train.six_step r (PK k) j h q _ s (proj1 R0) ltac:(pose proof (large_scale k K);unfold PK;lia) J I Q H) as (a & E & B).
   cbn [length map vtrain]. rewrite E. replace (q+S (length js)) with (S q+length js) by lia.
   exact (IH (S q) _ ltac:(lia) B).
Qed.
Lemma lean_read_r r k p t j h q s :
 rOK r -> 3<=k -> j<>KV -> 64<=q -> q+PK k+1<=ceiling k ->
 P0K k<=p<PK k -> broad k (t-2)%N -> snugR r k j h q 2 s ->
 exists d,vtrain s (fast_lean p (PK k-p-1) t++dtsN p)=Some d /\ snugR r k j h (q+PK k+1) 2 d.
Proof.
 intros R0 K J Q C P W F.
 set (js:=rev (seq 1 (PK k-p-1))).
 assert (L:length js=PK k-p-1) by (unfold js;rewrite length_rev,length_seq;reflexivity).
 assert (I:Forall (fun i=>p+i<=PK k) js).
 { apply Forall_forall. unfold js. intros i A. rewrite <-in_rev in A. apply in_seq in A. lia. }
 destruct (six_series_r r k p j h _ R0 K J I q s Q F) as (a & E & B).
 destruct (broad_train_r r k j h [(t-2)%N] _ R0 K J ltac:(constructor;[exact W|constructor])
   (inner_gap k p P) (q+length js) 2 a ltac:(lia) ltac:(cbn [length];lia) B)
   as (b & R & D).
 rewrite six_res in D. cbn [length] in D.
 destruct (units_read_r r k j h p R0 K J ltac:(lia) (q+length js+1+1) b ltac:(lia) D) as (d & V & T).
 exists d. split.
 - unfold fast_lean. fold js. rewrite vtrain_app,vtrain_app,E.
   cbn [app] in R. rewrite R. exact V.
 - replace (q+PK k+1) with (q+length js+1+1+p) by lia. exact T.
Qed.
End lin3f10_body.

Module lin3f10_stage.
Import lin3e35_kap lin3e17_val lin3e707_train lin3e708_shape lin3e331_unit lin3e709_body lin3f10_guard lin3f10_train lin3f10_body lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition phase_r r k (f:bool) q :=
 if f then snugR r k KE 1 q 2 else snugR r k K1 0 q 2.
Lemma core_read_r r k G n m o j h q s :
 rOK r -> 3<=k -> j<>KV -> 64<=q -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> snugR r k j h q 2 s ->
 exists d,vtrain s (core k o)=Some d /\ snugR r k j h (q+length (core k o)) 2 d.
Proof.
 intros R0 K J Q C D F. destruct D as [g xs A B X Y|p t g xs L T A B X Y].
 - cbn [core]. rewrite dtsN_length. exact (units_read_r r k j h _ R0 K J (le_n _) _ _ Q F).
 - cbn [core]. rewrite app_length,dtsN_length.
   assert (H:length (fast_lean p (PK k-p-1) t)=PK k-p-1+2).
   { unfold fast_lean. rewrite app_length,length_map,length_rev,length_seq. reflexivity. }
   rewrite H. replace (q+(PK k-p-1+2+p)) with (q+PK k+1) by lia.
   exact (lean_read_r r _ _ _ _ _ _ _ R0 K J Q C L T F).
Qed.
End lin3f10_stage.
