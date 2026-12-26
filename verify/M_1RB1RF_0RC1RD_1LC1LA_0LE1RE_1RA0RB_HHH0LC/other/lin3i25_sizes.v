From L3 Require lin3e197_dash.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e201_apply lin3e217_train lin3e218_return lin3e221_loop lin3e223_place lin3e224_cross lin3e225_path lin3e226_train lin3e226_space lin3e233_train lin3e233_mark lin3e240_guard lin3e242_limit lin3e521_scale.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation z3 := lin3e233_train.z3.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation scales4 := lin3e240_guard.scales4.
Local Notation spacing := lin3e521_scale.spacing.
Local Notation finalSize := lin3e242_limit.finalSize.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation level := lin3e221_loop.level.
Fixpoint rowP (C J:nat) : nat := match J with 0 => C | S i => Pnx (rowP C i) end.
Definition exitOf (C J E:nat) : nat := 3+z3 (S (rowP C J)) (E-2).
Definition touchOf (C J E:nat) : nat := finalSize (PEof (rowP C J)) (E-1).
Fixpoint farE (e C J:nat) : nat :=
 match J with 0 => e | S i => touchOf C i (exitOf C i (farE e C i)) end.
Definition farX (e C J:nat) : nat := exitOf C J (farE e C J).
Lemma rowP_closed C J : 3*rowP C J+8=4^J*(3*C+8).
Proof.
 induction J as [|J IH];[simpl;lia|].
 change (rowP C (S J)) with (Pnx (rowP C J)). rewrite Nat.pow_succ_r'. unfold Pnx. lia.
Qed.
Lemma farE_low e C J : e<=farE e C J.
Proof.
 induction J as [|J IH];[apply le_n|].
 change (farE e C (S J)) with (touchOf C J (exitOf C J (farE e C J))).
 unfold touchOf,exitOf,finalSize,z3,PEof. lia.
Qed.
Lemma farE_step e C J : 2<=e -> farE e C (S J)=farE e C J+3*rowP C J+9.
Proof.
 intro H. pose proof (farE_low e C J).
 change (farE e C (S J)) with (touchOf C J (exitOf C J (farE e C J))).
 unfold touchOf,exitOf,finalSize,z3,PEof. lia.
Qed.
Lemma farX_step e C J : 2<=e -> farX e C J=farE e C J+rowP C J+4.
Proof.
 intro H. pose proof (farE_low e C J). unfold farX,exitOf,z3. lia.
Qed.
Theorem farE_closed e C J : 2<=e -> 3*farE e C J+(3*C+8)=3*e+4^J*(3*C+8)+3*J.
Proof.
 intro H. induction J as [|J IH];[simpl;lia|].
 rewrite (farE_step e C J H). pose proof (rowP_closed C J). rewrite Nat.pow_succ_r'. lia.
Qed.
Theorem farX_closed e C J : 2<=e -> 3*farX e C J+(3*C+8)+4=3*e+2*(4^J*(3*C+8))+3*J+8.
Proof.
 intro H. rewrite (farX_step e C J H).
 pose proof (farE_closed e C J H). pose proof (rowP_closed C J). lia.
Qed.
Lemma far_under e C J : 2<=e -> e+J+4<=C -> farE e C J+4<=rowP C J.
Proof.
 intros H G. pose proof (farE_closed e C J H). pose proof (rowP_closed C J). lia.
Qed.
Theorem life_spacing e C J : 10<=e -> e+J+4<=C -> spacing (rowP C J) (farX e C J-1).
Proof.
 intros H G. pose proof (far_under e C J ltac:(lia) G). pose proof (farE_low e C J).
 rewrite (farX_step e C J ltac:(lia)). unfold spacing,PEof. lia.
Qed.
Theorem touch_scales e C J : 10<=e -> e+J+4<=C -> scales4 (PEof (rowP C J)) (farX e C J-1).
Proof.
 intros H G. pose proof (far_under e C J ltac:(lia) G). pose proof (farE_low e C J).
 rewrite (farX_step e C J ltac:(lia)). unfold scales4,PEof. lia.
Qed.
Theorem exit_scales e C J : 10<=e -> e+J+5<=C ->
 scales3 (S (rowP C (S J))) (farE e C (S J)-2).
Proof.
 intros H G. pose proof (far_under e C (S J) ltac:(lia) ltac:(lia)). pose proof (farE_low e C (S J)).
 pose proof (farE_step e C J ltac:(lia)). pose proof (farE_low e C J).
 change (rowP C (S J)) with (Pnx (rowP C J)) in *. unfold scales3,Pnx in *. lia.
Qed.
Lemma farE_mono e C J : 2<=e -> farE e C J<=farX e C J /\ farX e C J<=farE e C (S J).
Proof.
 intro H. rewrite (farX_step e C J H),(farE_step e C J H). lia.
Qed.
Theorem exit_gap n :
 4*exitSize n+22*P0K (level n)+38=4*Pnx (upperP (level n)).
Proof.
 destruct (lin3e217_train.older_sizes n) as (_ & D & _).
 destruct (lin3e201_apply.sizes n) as (_ & W & _).
 unfold lin3e226_space.exitSize,lin3e226_train.trainExit,lin3e225_path.childP,lin3e224_cross.qHigh,
   lin3e221_loop.level,lin3e223_place.upperP,Pnx,lin3e218_return.depth,PK,lin3e197_dash.wide in *.
 cbv zeta in D. lia.
Qed.
Theorem growth_room n J : J+5<=5*P0K (level n) ->
 exitSize n+J+5<=Pnx (upperP (level n)).
Proof. intro H. pose proof (exit_gap n). lia. Qed.
Theorem level_life n J : let e:=exitSize n in let C:=Pnx (upperP (level n)) in
 10<=e -> J+5<=5*P0K (level n) ->
 spacing (rowP C J) (farX e C J-1) /\ scales4 (PEof (rowP C J)) (farX e C J-1) /\
 scales3 (S (rowP C (S J))) (farE e C (S J)-2).
Proof.
 intros e C H G. pose proof (growth_room n J G) as R. fold e C in R.
 split;[exact (life_spacing e C J H ltac:(lia))|].
 split;[exact (touch_scales e C J H ltac:(lia))|exact (exit_scales e C J H R)].
Qed.
Lemma exit_ten n : 10<=exitSize n.
Proof.
 destruct (lin3e226_space.exit_scale n) as (A & _ & _).
 unfold lin3e226_space.exitSize,lin3e226_train.trainExit. lia.
Qed.
Theorem level_rows n J : let e:=exitSize n in let C:=Pnx (upperP (level n)) in
 J+5<=5*P0K (level n) ->
 spacing (rowP C J) (farX e C J-1) /\ scales4 (PEof (rowP C J)) (farX e C J-1) /\
 scales3 (S (rowP C (S J))) (farE e C (S J)-2).
Proof. intros e C G. exact (level_life n J (exit_ten n) G). Qed.
Theorem level_far n J : let e:=exitSize n in let C:=Pnx (upperP (level n)) in
 3*farE e C J+(3*C+8)=3*e+4^J*(3*C+8)+3*J /\
 3*farX e C J+(3*C+8)+4=3*e+2*(4^J*(3*C+8))+3*J+8.
Proof.
 intros e C. pose proof (exit_ten n).
 split;[apply farE_closed|apply farX_closed];fold e;lia.
Qed.
