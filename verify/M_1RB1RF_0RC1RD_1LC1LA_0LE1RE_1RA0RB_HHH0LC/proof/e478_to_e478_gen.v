(* 4 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import d0_to_e18_cycle e0_to_e0_fastphi e107_to_e472_return e111_conv_to_int e134_to_i06_rear e15_to_e17_bval e331_to_e709_stage
 e83_to_e105_model.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e714_train.
Import List lin3e105_skel lin3e111_int lin3e123_tg lin3e0_fastphi lin3e707_cost lin3e17_val lin3e707_train lin3e714_reserve lin3e714_step lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ranged P g := (p4 P<=Z.of_N g<=64*p4 P)%Z.
Definition limit P := (4*P+16)^2.
Lemma big_price P : 128<=P -> (64<=p4 P)%Z.
Proof.
 intro L. rewrite p4_eq. change 64%Z with (4^3)%Z. apply Z.pow_le_mono_r;lia.
Qed.
Lemma scale_marker r P j h q b s g :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P -> j<>KV ->
 margin r (p4 P) j h q b s -> ranged P g ->
 exists d,vmk s g=Some d /\ margin r (p4 P) j h (S q) (rN g) d.
Proof.
 intros R L (Q & C) J H (A & B). pose proof (big_price _ L).
 pose proof (small_cost P q L C).
 apply bank_marker with (b:=b);try assumption.
 unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];lia.
Qed.
Lemma six_step r P j h q p s : (1<=r)%Z -> 128<=P -> j<>KV -> p<=P -> 64<=q -> margin r (p4 P) j h q 2 s ->
 exists d,vmk s (6*LpF p)%N=Some d /\ margin r (p4 P) j h (S q) 2 d.
Proof.
 intros R L J A Q H. destruct (six_bound p P A) as (Y & U). rewrite <-(six_res p).
 exact (marker_any r (p4 P) j h q 2 s (6*LpF p)%N R (big_price _ L) Q J H ltac:(destruct j;[exact (N2Z.is_nonneg _)|exact Y|contradiction]) U).
Qed.
Lemma six_train r P j h p : (1<=r)%Z -> 128<=P -> j<>KV -> p<=P -> forall q s,64<=q -> margin r (p4 P) j h q 2 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) j h (q+p) 2 d.
Proof.
 intros R L J. induction p as [|p IH];intros A q s Q H.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (six_step r P j h q p s R L J ltac:(lia) Q H) as (u & E & V).
   cbn [dtsN vtrain]. rewrite E. replace (q+S p) with (S q+p) by lia. exact (IH ltac:(lia) (S q) _ ltac:(lia) V).
Qed.
Lemma scale_six r P j h p :
 (1<=r)%Z -> 128<=P -> j<>KV -> p<=P ->
 forall q s,64<=q -> q+p<=limit P -> margin r (p4 P) j h q 2 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) j h (q+p) 2 d.
Proof. intros R L J A q s Q _. exact (six_train r P j h p R L J A q s Q). Qed.
(* a whole train, for any residue c the first marker can pay *)
Lemma pay_train r P j h q c s p : (1<=r)%Z -> 128<=P -> j<>KV -> 1<=p<=S P -> 64<=q -> (mkGc j c q<=Z.of_N (6*LpF (p-1)))%Z -> margin r (p4 P) j h q c s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) j h (q+p) 2 d.
Proof.
 intros R L J K Q G F. destruct p as [|p];[lia|]. replace (S p-1) with p in G by lia.
 destruct (marker_any r (p4 P) j h q c s (6*LpF p)%N R (big_price _ L) Q J F G (proj2 (six_bound p P ltac:(lia)))) as (u & E & H).
 rewrite six_res in H. replace (q+S p) with (S q+p) by lia. cbn [vtrain dtsN]. rewrite E.
 exact (six_train r P j h p R L J ltac:(lia) (S q) u ltac:(lia) H).
Qed.
End lin3e714_train.

Module lin3e737_ramp.
Import lin3e105_skel lin3e93_sweep.
Local Opaque p4.
Definition halfP P := 2*P+6.
Definition smallFee P g :=
 (p4 P<=Z.of_N g<=p4 (halfP P))%Z /\ rN g=1.
End lin3e737_ramp.

Module lin3e723_train.
Import lin3e20_zone lin3e111_marg lin3e707_cost lin3e714_train lin3e93_sweep.
Local Opaque p4 BQ.
Definition wideEnough P q :=
 128<=P /\ 64<=q /\ q+(2*P+2)<=limit (2*P+1).
Lemma wider P q :
 q<=limit P+3 -> 128<=P -> 64<=q -> wideEnough P q.
Proof.
 intros G H L. unfold wideEnough,limit in *. rewrite Nat.pow_2_r in G|-*. repeat split;nia.
Qed.
Lemma upper_cost P q :
 wideEnough P q ->
 (BQ q<=p4 (2*P+1)<=p4 (Pnx P))%Z /\
 q+(2*P+2)<=limit (Pnx P).
Proof.
 intros (L & Q & D).
 split;[split|].
 - apply small_cost;[lia|unfold limit in D;lia].
 - rewrite !p4_eq. apply Z.pow_le_mono_r;unfold Pnx;lia.
 - unfold limit,Pnx in *. rewrite Nat.pow_2_r in D|-*. nia.
Qed.
End lin3e723_train.

Module lin3e478_gen.
Import List lin3e83_law lin3e134_fast lin3e478_ratio.
Local Open Scope Z_scope.
Definition tag c p x a :=
 vSW c p (x+8*Z.of_nat (a+1)) (1021*1021^Z.of_nat a).
Lemma bracket_ent c p x a : bracket c x a ->
 entB c p x a (tag c p x a) (1021^Z.of_nat a)=true.
Proof.
 intros (X & A & B). unfold entB,tag.
 apply andb_true_iff. split.
 - apply andb_true_iff. split.
   + rewrite p2_pow. apply Z.ltb_lt. exact A.
   + apply negb_true_iff. apply Z.ltb_ge. rewrite p2_pow.
     change (limit x (a+1)<=7395*c*(1021*1021^Z.of_nat a)).
     rewrite lift_limit by lia. change (256^Z.of_nat 1) with 256.
     unfold price in B. lia.
 - destruct (vSW _ _ _ _);[apply Nat.eqb_refl|reflexivity].
Qed.
Definition entry c p x a := (a,tag c p x a,1021^Z.of_nat a).
Definition known c p x a l :=
 (1<=a)%nat /\ bracket c x a /\
 (exists tl,l=entry c p x a::tl) /\
 forall n, (a+2<=n)%nat -> chkW c p (x+8) n l=true.
Lemma add_entry c p x a l :
 known c p x a l ->
 let j:=(a+stride c x a)%nat in
 known c p (x+8) j (entry c p (x+8) j::l).
Proof.
 intros (A & B & (tl & ->) & H) j.
 pose proof (next_bracket _ _ _ B) as J. fold j in J.
 assert (Q:(a+4<=j<=a+5)%nat) by
   (unfold j,stride;destruct (_ <? _);lia).
 split;[lia|]. split;[exact J|]. split;[eexists;reflexivity|].
 intros n N. change (chkW c p (x+8+8) n (entry c p (x+8) j::entry c p x a::tl)=true).
 specialize (H (j+1)%nat ltac:(lia)).
 unfold entry in *. cbn [chkW] in H |- *.
 replace (x+8+8-8) with (x+8) by lia.
 rewrite H,bracket_ent by exact J. unfold roomb.
 repeat rewrite andb_true_iff. repeat split;try (apply Nat.leb_le;lia);try (apply Nat.ltb_lt;lia).
 - apply orb_true_iff. left. apply Nat.ltb_lt. lia.
 - apply Z.eqb_eq. rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Fixpoint final_count c x a k :=
 match k with
 | O => a
 | S t => final_count c (x+8) (a+stride c x a)%nat t
 end.
Theorem generate c p k : forall x a l, known c p x a l ->
 let out:=genR c p (x+8) k a (1021^Z.of_nat a) l in
 known c p (x+8*Z.of_nat k) (final_count c x a k) out.
Proof.
 induction k as [|k IH];intros x a l H out.
 - replace (x+8*Z.of_nat 0) with x by lia. exact H.
 - pose proof (add_entry _ _ _ _ _ H) as B.
   pose proof (next_bracket _ _ _ (proj1 (proj2 H))) as J.
   set (j:=(a+stride c x a)%nat) in *.
   assert (Q:(a<=j<a+8)%nat) by (unfold j,stride;destruct (_ <? _);lia).
   unfold out. cbn [genR final_count]. rewrite (choose _ _ _ J _ _ Q).
   replace (x+8*Z.of_nat (S k)) with (x+8+8*Z.of_nat k) by lia.
   exact (IH _ _ _ B).
Qed.
End lin3e478_gen.
