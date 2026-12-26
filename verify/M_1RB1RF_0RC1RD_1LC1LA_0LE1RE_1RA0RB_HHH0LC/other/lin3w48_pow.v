From L3 Require lin3w08_pow.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Notation fl := lin3w08_pow.fl.
Notation val := lin3w08_pow.val.
Notation okf := lin3w08_pow.okf.
Notation UB := lin3w08_pow.UB.
Notation LB := lin3w08_pow.LB.
Notation mulF := lin3w08_pow.mulF.
Notation muU := lin3w08_pow.muU.
Notation muD := lin3w08_pow.muD.
Notation ltT := lin3w08_pow.ltT.
Notation geT := lin3w08_pow.geT.
Notation leF := lin3w08_pow.leF.
Notation p2n := lin3w08_pow.p2n.
Notation val_n := lin3w08_pow.val_n.
Notation shift_bounds := lin3w08_pow.shift_bounds.
Notation mulF_val := lin3w08_pow.mulF_val.
Notation pow_xO := lin3w08_pow.pow_xO.
Notation pow_xI := lin3w08_pow.pow_xI.
Notation muU_ok := lin3w08_pow.muU_ok.
Notation muD_ok := lin3w08_pow.muD_ok.
Notation UB_two := lin3w08_pow.UB_two.
Notation LB_two := lin3w08_pow.LB_two.
Notation lt_two := lin3w08_pow.lt_two.
Notation ge_two := lin3w08_pow.ge_two.
Notation le_bounds := lin3w08_pow.le_bounds.
Notation lamT_low := lin3w08_pow.lamT_low.
Section Width.
Variable W : Z.
Definition cutW (c:Z) : Z := Z.max 0 (Z.log2 c+1-W).
Definition upW (f:fl) : fl := let s:=cutW (fst f) in if s =? 0 then f else (Z.shiftr (fst f) s+1,snd f+s).
Definition dnW (f:fl) : fl := let s:=cutW (fst f) in if s =? 0 then f else (Z.shiftr (fst f) s,snd f+s).
Definition mulUW (f g:fl) : fl := upW (mulF f g).
Definition mulDW (f g:fl) : fl := dnW (mulF f g).
Fixpoint powUW (f:fl) (p:positive) : fl :=
 match p with xH => f | xO q => let h:=powUW f q in mulUW h h | xI q => let h:=powUW f q in mulUW f (mulUW h h) end.
Fixpoint powDW (f:fl) (p:positive) : fl :=
 match p with xH => f | xO q => let h:=powDW f q in mulDW h h | xI q => let h:=powDW f q in mulDW f (mulDW h h) end.
Lemma cutW_n c : 0<=cutW c. Proof. unfold cutW. lia. Qed.
Lemma upW_ok x f : UB x f -> UB x (upW f).
Proof.
 intros ((C & A) & H). unfold upW. destruct (Z.eqb_spec (cutW (fst f)) 0) as [E|E];[repeat split;assumption|].
 pose proof (cutW_n (fst f)) as S. destruct (shift_bounds (fst f) (cutW (fst f)) C S) as (B1 & _ & B3).
 cbv zeta. split;[split;cbn [fst snd];lia|]. unfold val in *. cbn [fst snd].
 rewrite (Z.add_comm (snd f)),Z.pow_add_r,Z.mul_assoc by assumption.
 apply (Z.le_trans _ _ _ H). apply Z.mul_le_mono_nonneg_r;[apply p2n|exact B3].
Qed.
Lemma dnW_ok x f : LB x f -> LB x (dnW f).
Proof.
 intros ((C & A) & H). unfold dnW. destruct (Z.eqb_spec (cutW (fst f)) 0) as [E|E];[repeat split;assumption|].
 pose proof (cutW_n (fst f)) as S. destruct (shift_bounds (fst f) (cutW (fst f)) C S) as (B1 & B2 & _).
 cbv zeta. split;[split;cbn [fst snd];lia|]. unfold val in *. cbn [fst snd].
 rewrite (Z.add_comm (snd f)),Z.pow_add_r,Z.mul_assoc by assumption.
 refine (Z.le_trans _ _ _ _ H). apply Z.mul_le_mono_nonneg_r;[apply p2n|exact B2].
Qed.
Lemma mulUW_ok x y f g : 0<=x -> 0<=y -> UB x f -> UB y g -> UB (x*y) (mulUW f g).
Proof.
 intros X Y (F & A) (G & B). apply upW_ok. destruct (mulF_val f g F G) as (O & E).
 split;[exact O|]. rewrite E. apply Z.mul_le_mono_nonneg;assumption.
Qed.
Lemma mulDW_ok x y f g : LB x f -> LB y g -> LB (x*y) (mulDW f g).
Proof.
 intros (F & A) (G & B). apply dnW_ok. destruct (mulF_val f g F G) as (O & E).
 split;[exact O|]. rewrite E. apply Z.mul_le_mono_nonneg;[apply val_n;exact F|exact A|apply val_n;exact G|exact B].
Qed.
Theorem powUW_ok x f p : 0<=x -> UB x f -> UB (x^Zpos p) (powUW f p).
Proof.
 intros X H. induction p as [q IH|q IH|].
 - rewrite pow_xI. cbn [powUW]. cbv zeta. assert (N:0<=x^Zpos q) by (apply Z.pow_nonneg;exact X).
   apply mulUW_ok;[exact X|apply Z.mul_nonneg_nonneg;exact N|exact H|apply mulUW_ok;assumption].
 - rewrite pow_xO. cbn [powUW]. cbv zeta. assert (N:0<=x^Zpos q) by (apply Z.pow_nonneg;exact X).
   apply mulUW_ok;assumption.
 - rewrite Z.pow_1_r. exact H.
Qed.
Theorem powDW_ok x f p : LB x f -> LB (x^Zpos p) (powDW f p).
Proof.
 intro H. induction p as [q IH|q IH|].
 - rewrite pow_xI. cbn [powDW]. cbv zeta. apply mulDW_ok;[exact H|apply mulDW_ok;exact IH].
 - rewrite pow_xO. cbn [powDW]. cbv zeta. apply mulDW_ok;exact IH.
 - rewrite Z.pow_1_r. exact H.
Qed.
End Width.
Definition baseW : Z := 1024.
Definition expW (p:positive) : Z := Zpos (Pos.size p)+128.
Definition upN (f:fl) : fl := upW baseW f.
Definition dnN (f:fl) : fl := dnW baseW f.
Definition mulU (f g:fl) : fl := mulUW baseW f g.
Definition mulD (f g:fl) : fl := mulDW baseW f g.
Definition powU (f:fl) (p:positive) : fl := let w:=expW p in powUW w (upW w f) p.
Definition powD (f:fl) (p:positive) : fl := let w:=expW p in powDW w (dnW w f) p.
Definition nextU (f:fl) : fl := let h:=mulU f (muU f) in mulU h h.
Definition nextD (f:fl) : fl := let h:=mulD f (muD f) in mulD h h.
Lemma upN_ok x f : UB x f -> UB x (upN f). Proof. apply upW_ok. Qed.
Lemma dnN_ok x f : LB x f -> LB x (dnN f). Proof. apply dnW_ok. Qed.
Lemma mulU_ok x y f g : 0<=x -> 0<=y -> UB x f -> UB y g -> UB (x*y) (mulU f g). Proof. apply mulUW_ok. Qed.
Lemma mulD_ok x y f g : LB x f -> LB y g -> LB (x*y) (mulD f g). Proof. apply mulDW_ok. Qed.
Theorem powU_ok x f p : 0<=x -> UB x f -> UB (x^Zpos p) (powU f p).
Proof. intros X H. unfold powU. cbv zeta. apply powUW_ok;[exact X|apply upW_ok;exact H]. Qed.
Theorem powD_ok x f p : LB x f -> LB (x^Zpos p) (powD f p).
Proof. intro H. unfold powD. cbv zeta. apply powDW_ok. apply dnW_ok. exact H. Qed.
Lemma nextD_ok x f : 1<=x -> LB x f -> LB (lamNext x) (nextD f).
Proof.
 intros X H. unfold lamNext,nextD. cbv zeta. rewrite Z.pow_2_r.
 apply mulD_ok;(apply mulD_ok;[exact H|apply muD_ok;assumption]).
Qed.
Lemma UB_const c : 0<=c -> UB c (upN (c,0)).
Proof. intro C. apply upN_ok. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. change (2^0) with 1. lia. Qed.
Lemma LB_const c : 0<=c -> LB c (dnN (c,0)).
Proof. intro C. apply dnN_ok. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. change (2^0) with 1. lia. Qed.
Theorem pow_lt l lf p t X : 0<=l -> 0<=t -> UB l lf -> ltT (mulU (powU lf p) (upN (t,0))) X=true -> l^Zpos p*t<2^X.
Proof.
 intros L T U H. refine (lt_two _ _ _ _ H).
 apply mulU_ok;[apply Z.pow_nonneg;exact L|exact T|apply powU_ok;assumption|apply UB_const;exact T].
Qed.
Theorem pow_ge l lf p t X : 0<=t -> LB l lf -> geT (mulD (powD lf p) (dnN (t,0))) X=true -> 2^X<=l^Zpos p*t.
Proof.
 intros T U H. refine (ge_two _ _ _ _ H). apply mulD_ok;[apply powD_ok;exact U|apply LB_const;exact T].
Qed.
Fixpoint lamU (i:nat) : fl := match i with O => upN (lam2,0) | S j => nextU (lamU j) end.
Fixpoint lamD (i:nat) : fl := match i with O => dnN (lam2,0) | S j => nextD (lamD j) end.
Theorem lamD_ok i : LB (lamT i) (lamD i).
Proof.
 induction i as [|i IH];[cbn [lamT lamD];apply LB_const;unfold lam2;lia|].
 cbn [lamT lamD]. apply nextD_ok;[apply lamT_low|exact IH].
Qed.
