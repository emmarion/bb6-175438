(* lin3xg8_pow: the power, product and square routines of lin3w48_pow over the kernels of lin3xg8_kern: the SAME functions, for all arguments (no rounding changes).
   shareD / shareU f e0: all powers of f whose exponent starts with the leading bits of e0 share that part of the ladder; still the same values. *)
From L3 Require lin3w08_pow lin3w48_pow lin3xg8_kern.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3xg8_kern.
Local Open Scope Z_scope.
Fixpoint long (n:nat) (p:positive) : bool := match n,p with O,_ => true | S m,xH => false | S m,(xO q|xI q) => long m q end.
Definition mulP (a b:positive) : positive := if long 40 a then if long 40 b then match Pos.compare a b with Gt => mulK b a | _ => mulK a b end else Pos.mul a b else Pos.mul a b.
Lemma mulP_ok a b : mulP a b=(a*b)%positive.
Proof. unfold mulP. destruct (long 40 a),(long 40 b);try reflexivity. destruct (Pos.compare a b);rewrite mulK_ok;[reflexivity|reflexivity|apply Pos.mul_comm]. Qed.
Definition signed (m:positive->positive) (z:Z) : Z := match z with Z0 => Z0 | Zpos y => Zpos (m y) | Zneg y => Zneg (m y) end.
Definition mulZ (c:Z) : Z -> Z := match c with Zpos a => let m:=mulK a in signed m | _ => Z.mul c end.
Lemma mulZ_ok c z : mulZ c z=c*z.
Proof. destruct c as [|a|a];try reflexivity. unfold mulZ. cbv zeta. destruct z as [|y|y];cbn [signed];rewrite ?mulK_ok;reflexivity. Qed.
Definition mulQ (x y:Z) : Z := match x,y with Zpos a,Zpos b => Zpos (mulP a b) | _,_ => x*y end.
Lemma mulQ_ok x y : mulQ x y=x*y.
Proof. destruct x as [|a|a],y as [|b|b];try reflexivity. cbn [mulQ]. rewrite mulP_ok. reflexivity. Qed.
Definition sqZ (d:nat) (z:Z) : Z := match z with Z0 => Z0 | Zpos a | Zneg a => Zpos (ksq d a) end.
Lemma sqZ_ok d z : sqZ d z=z*z. Proof. destruct z as [|a|a];cbn [sqZ];rewrite ?ksq_ok;reflexivity. Qed.
Definition depth (W:Z) : nat := if W<=?160 then 0%nat else if W<=?350 then 1%nat else if W<=?800 then 2%nat else 3%nat.
(* one ladder for both roundings: rd is upW w or dnW w *)
Section Ladder.
Variables (rd:fl->fl) (d:nat) (f:fl) (mt:Z->Z).
Definition sqF (h:fl) : fl := rd (sqZ d (fst h),snd h+snd h).
Definition mtF (h:fl) : fl := rd (mt (fst h),snd f+snd h).
Fixpoint go (p:positive) : fl := match p with xH => f | xO q => sqF (go q) | xI q => mtF (sqF (go q)) end.
Variables (q0:positive) (h0:fl).
Fixpoint goM (p:positive) : fl := if Pos.eqb p q0 then h0 else match p with xH => f | xO q => sqF (goM q) | xI q => mtF (sqF (goM q)) end.
Lemma goM_ok : h0=go q0 -> forall p,goM p=go p.
Proof.
 intros H p. induction p as [q IH|q IH|];cbn [goM go];match goal with |- (if ?b then _ else _)=_ => destruct b eqn:E end;
 try (apply Pos.eqb_eq in E;rewrite H,<-E;reflexivity);rewrite ?IH;reflexivity.
Qed.
End Ladder.
Lemma go_up w d f mt : (forall z,mt z=fst f*z) -> forall p,go (upW w) d f mt p=powUW w f p.
Proof. intros H p. induction p as [q IH|q IH|];cbn [go powUW];cbv zeta;unfold mtF,sqF,mulUW,lin3w08_pow.mulF;rewrite ?H,?sqZ_ok,?IH;reflexivity. Qed.
Lemma go_dn w d f mt : (forall z,mt z=fst f*z) -> forall p,go (dnW w) d f mt p=powDW w f p.
Proof. intros H p. induction p as [q IH|q IH|];cbn [go powDW];cbv zeta;unfold mtF,sqF,mulDW,lin3w08_pow.mulF;rewrite ?H,?sqZ_ok,?IH;reflexivity. Qed.
Definition mulUq (f g:fl) : fl := upN (mulQ (fst f) (fst g),snd f+snd g).
Definition mulDq (f g:fl) : fl := dnN (mulQ (fst f) (fst g),snd f+snd g).
Lemma mulUq_ok f g : mulUq f g=mulU f g. Proof. unfold mulUq. rewrite mulQ_ok. reflexivity. Qed.
Lemma mulDq_ok f g : mulDq f g=mulD f g. Proof. unfold mulDq. rewrite mulQ_ok. reflexivity. Qed.
Definition multF (p:positive) (c:Z) : Z -> Z := if long 24 p then mulZ c else Z.mul c.
Lemma multF_ok p c z : multF p c z=c*z. Proof. unfold multF. destruct (long 24 p);[apply mulZ_ok|reflexivity]. Qed.
Definition powUq (f:fl) (p:positive) : fl := let w:=expW p in let g:=upW w f in let mt:=multF p (fst g) in go (upW w) (depth w) g mt p.
Definition powDq (f:fl) (p:positive) : fl := let w:=expW p in let g:=dnW w f in let mt:=multF p (fst g) in go (dnW w) (depth w) g mt p.
Theorem powUq_ok f p : powUq f p=powU f p. Proof. unfold powUq,powU. cbv zeta. apply go_up. intro z. apply multF_ok. Qed.
Theorem powDq_ok f p : powDq f p=powD f p. Proof. unfold powDq,powD. cbv zeta. apply go_dn. intro z. apply multF_ok. Qed.
Definition zpUq (f:fl) (e:Z) : fl := match e with Zpos p => powUq f p | _ => (1,0) end.
Definition zpDq (f:fl) (e:Z) : fl := match e with Zpos p => powDq f p | _ => (1,0) end.
Theorem zpUq_ok f e : zpUq f e=zpU f e. Proof. destruct e;try reflexivity. apply powUq_ok. Qed.
Theorem zpDq_ok f e : zpDq f e=zpD f e. Proof. destruct e;try reflexivity. apply powDq_ok. Qed.
Definition head (p:positive) : positive := Pos.div2 (Pos.div2 (Pos.div2 (Pos.div2 (Pos.div2 (Pos.div2 p))))).
Definition shareD (f:fl) (e0:Z) : Z -> fl := match e0 with
 | Zpos p0 => let w:=expW p0 in let g:=dnW w f in let mt:=multF p0 (fst g) in let dd:=depth w in let q0:=head p0 in let h0:=go (dnW w) dd g mt q0 in
   fun e => match e with Zpos p => if expW p=?w then goM (dnW w) dd g mt q0 h0 p else powDq f p | _ => (1,0) end
 | _ => zpDq f end.
Theorem shareD_ok f e0 e : shareD f e0 e=zpD f e.
Proof.
 destruct e0 as [|p0|p0];cbn [shareD];try apply zpDq_ok. destruct e as [|p|p];try reflexivity. cbv zeta.
 destruct (expW p=?expW p0) eqn:E;[|apply powDq_ok]. apply Z.eqb_eq in E. rewrite goM_ok by reflexivity. cbn [zpD]. unfold powD. cbv zeta. rewrite <-E. apply go_dn. intro z. apply multF_ok.
Qed.
Definition nextDq (f:fl) : fl := let h:=mulDq f (lin3w08_pow.muD f) in dnN (sqZ 3 (fst h),snd h+snd h).
Lemma nextDq_ok f : nextDq f=nextD f. Proof. unfold nextDq,nextD. cbv zeta. rewrite sqZ_ok,mulDq_ok. reflexivity. Qed.
Definition stepUq (f:fl) : fl := let h:=mulUq f (mxU f) in upN (sqZ 3 (fst h),snd h+snd h).
Lemma stepUq_ok f : stepUq f=(let h:=mulU f (mxU f) in mulU h h). Proof. unfold stepUq. cbv zeta. rewrite sqZ_ok,mulUq_ok. reflexivity. Qed.
