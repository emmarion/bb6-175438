From L3 Require lin3w08_pow lin3w48_pow.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Class Width := mkW { wB : option Z; wS : Z; wS_ok : (wS<=?1073741808)=true }.
Definition old : Width := {| wB:=Some 1024; wS:=1000000; wS_ok:=eq_refl |}.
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
Notation mulF_val := lin3w08_pow.mulF_val.
Notation muU_ok := lin3w08_pow.muU_ok.
Notation muD_ok := lin3w08_pow.muD_ok.
Notation UB_two := lin3w08_pow.UB_two.
Notation LB_two := lin3w08_pow.LB_two.
Notation lt_two := lin3w08_pow.lt_two.
Notation ge_two := lin3w08_pow.ge_two.
Notation le_bounds := lin3w08_pow.le_bounds.
Notation lamT_low := lin3w08_pow.lamT_low.
Definition powE (f:fl) (p:positive) : fl := (fst f^Zpos p,snd f*Zpos p).
Lemma powE_val f p : okf f -> okf (powE f p) /\ val (powE f p)=val f^Zpos p.
Proof.
 intros (A & B). unfold powE,okf,val. cbn [fst snd]. split;[split;[apply Z.pow_nonneg;exact A|lia]|].
 rewrite Z.pow_mul_l,<-Z.pow_mul_r by (try exact B;lia). reflexivity.
Qed.
Section WidthS.
Context {wdt:Width}.
Lemma cap_le x : (x<=?wS)=true -> x<=1073741808.
Proof. intro H. apply Z.leb_le in H. pose proof wS_ok as K. apply Z.leb_le in K. lia. Qed.
Definition upN (f:fl) : fl := match wB with Some W => lin3w48_pow.upW W f | None => f end.
Definition dnN (f:fl) : fl := match wB with Some W => lin3w48_pow.dnW W f | None => f end.
Definition mulU (f g:fl) : fl := match wB with Some W => lin3w48_pow.mulUW W f g | None => mulF f g end.
Definition mulD (f g:fl) : fl := match wB with Some W => lin3w48_pow.mulDW W f g | None => mulF f g end.
Definition expB (W:Z) (p:positive) : Z := Zpos (Pos.size p)+(W-896).
Definition powU (f:fl) (p:positive) : fl := match wB with Some W => let w:=expB W p in lin3w48_pow.powUW w (lin3w48_pow.upW w f) p | None => powE f p end.
Definition powD (f:fl) (p:positive) : fl := match wB with Some W => let w:=expB W p in lin3w48_pow.powDW w (lin3w48_pow.dnW w f) p | None => powE f p end.
Definition capS (d:Z) : Z := match wB with Some W => Z.min (W+1376) d | None => d end.
Definition capB (d:Z) : bool := match wB with Some W => d<=?W+1376 | None => true end.
Lemma capS_le d : capS d<=d. Proof. unfold capS. destruct wB as [W|];lia. Qed.
Definition nextU (f:fl) : fl := let h:=mulU f (muU f) in mulU h h.
Definition nextD (f:fl) : fl := let h:=mulD f (muD f) in mulD h h.
Lemma upN_ok x f : UB x f -> UB x (upN f). Proof. unfold upN. destruct wB as [W|];[apply lin3w48_pow.upW_ok|auto]. Qed.
Lemma dnN_ok x f : LB x f -> LB x (dnN f). Proof. unfold dnN. destruct wB as [W|];[apply lin3w48_pow.dnW_ok|auto]. Qed.
Lemma mulU_ok x y f g : 0<=x -> 0<=y -> UB x f -> UB y g -> UB (x*y) (mulU f g).
Proof.
 unfold mulU. destruct wB as [W|];[apply lin3w48_pow.mulUW_ok|]. intros X Y (F & A) (G & B). destruct (mulF_val f g F G) as (O & E).
 split;[exact O|]. rewrite E. apply Z.mul_le_mono_nonneg;assumption.
Qed.
Lemma mulD_ok x y f g : LB x f -> LB y g -> LB (x*y) (mulD f g).
Proof.
 unfold mulD. destruct wB as [W|];[apply lin3w48_pow.mulDW_ok|]. intros (F & A) (G & B). destruct (mulF_val f g F G) as (O & E).
 split;[exact O|]. rewrite E. apply Z.mul_le_mono_nonneg;[apply val_n;exact F|exact A|apply val_n;exact G|exact B].
Qed.
Theorem powU_ok x f p : 0<=x -> UB x f -> UB (x^Zpos p) (powU f p).
Proof.
 intros X H. unfold powU. cbv zeta. destruct wB as [W|];[apply lin3w48_pow.powUW_ok;[exact X|apply lin3w48_pow.upW_ok;exact H]|].
 destruct H as (F & A). destruct (powE_val f p F) as (O & E). split;[exact O|]. rewrite E. apply Z.pow_le_mono_l. lia.
Qed.
Theorem powD_ok x f p : LB x f -> LB (x^Zpos p) (powD f p).
Proof.
 intro H. unfold powD. cbv zeta. destruct wB as [W|];[apply lin3w48_pow.powDW_ok;apply lin3w48_pow.dnW_ok;exact H|].
 destruct H as (F & A). destruct (powE_val f p F) as (O & E). split;[exact O|]. rewrite E. apply Z.pow_le_mono_l. split;[apply val_n;exact F|exact A].
Qed.
Lemma nextU_ok x f : 1<=x -> UB x f -> UB (lamNext x) (nextU f).
Proof.
 intros X H. unfold lamNext,nextU. cbv zeta. assert (M:0<=muL x) by (unfold muL;lia).
 rewrite Z.pow_2_r. assert (N:0<=x*muL x) by (apply Z.mul_nonneg_nonneg;lia).
 apply mulU_ok;try exact N;(apply mulU_ok;[lia|exact M|exact H|apply muU_ok;exact H]).
Qed.
Lemma nextD_ok x f : 1<=x -> LB x f -> LB (lamNext x) (nextD f).
Proof.
 intros X H. unfold lamNext,nextD. cbv zeta. rewrite Z.pow_2_r.
 apply mulD_ok;(apply mulD_ok;[exact H|apply muD_ok;assumption]).
Qed.
Lemma UB_const c : 0<=c -> UB c (upN (c,0)).
Proof. intro C. apply upN_ok. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. change (2^0) with 1. lia. Qed.
Lemma LB_const c : 0<=c -> LB c (dnN (c,0)).
Proof. intro C. apply dnN_ok. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. change (2^0) with 1. lia. Qed.
Fixpoint lamU (i:nat) : fl := match i with O => upN (lam2,0) | S j => nextU (lamU j) end.
Fixpoint lamD (i:nat) : fl := match i with O => dnN (lam2,0) | S j => nextD (lamD j) end.
Theorem lamU_ok i : UB (lamT i) (lamU i).
Proof.
 induction i as [|i IH];[cbn [lamT lamU];apply UB_const;unfold lam2;lia|].
 cbn [lamT lamU]. apply nextU_ok;[apply lamT_low|exact IH].
Qed.
Theorem lamD_ok i : LB (lamT i) (lamD i).
Proof.
 induction i as [|i IH];[cbn [lamT lamD];apply LB_const;unfold lam2;lia|].
 cbn [lamT lamD]. apply nextD_ok;[apply lamT_low|exact IH].
Qed.
End WidthS.
