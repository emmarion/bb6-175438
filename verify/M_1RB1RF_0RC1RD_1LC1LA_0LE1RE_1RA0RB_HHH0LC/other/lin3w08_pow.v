From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Definition fl := (Z*Z)%type.
Definition val (f:fl) : Z := fst f*2^snd f.
Definition okf (f:fl) : Prop := 0<=fst f /\ 0<=snd f.
Definition cutS (c:Z) : Z := Z.max 0 (Z.log2 c-191).
Definition upN (f:fl) : fl := let s:=cutS (fst f) in if s =? 0 then f else (Z.shiftr (fst f) s+1,snd f+s).
Definition dnN (f:fl) : fl := let s:=cutS (fst f) in if s =? 0 then f else (Z.shiftr (fst f) s,snd f+s).
Definition mulF (f g:fl) : fl := (fst f*fst g,snd f+snd g).
Definition mulU f g := upN (mulF f g).
Definition mulD f g := dnN (mulF f g).
Fixpoint powU (f:fl) (p:positive) : fl :=
 match p with xH => f | xO q => let h:=powU f q in mulU h h | xI q => let h:=powU f q in mulU f (mulU h h) end.
Fixpoint powD (f:fl) (p:positive) : fl :=
 match p with xH => f | xO q => let h:=powD f q in mulD h h | xI q => let h:=powD f q in mulD f (mulD h h) end.
Definition muU (f:fl) : fl := (4*fst f,snd f).
Definition muD (f:fl) : fl := if 3<=?4*fst f then (4*fst f-3,snd f) else (0,0).
Definition nextU f := let h:=mulU f (muU f) in mulU h h.
Definition nextD f := let h:=mulD f (muD f) in mulD h h.
Definition ltT (f:fl) (X:Z) : bool := (snd f<=?X) && (fst f<?2^(X-snd f)).
Definition geT (f:fl) (X:Z) : bool := (snd f<=?X) && (2^(X-snd f)<=?fst f).
Definition leF (f g:fl) : bool :=
 if snd f<=?snd g then fst f<=?fst g*2^(snd g-snd f) else fst f*2^(snd f-snd g)<=?fst g.
Definition UB (x:Z) (f:fl) : Prop := okf f /\ x<=val f.
Definition LB (x:Z) (f:fl) : Prop := okf f /\ val f<=x.
Lemma p2n a : 0<=2^a. Proof. apply Z.pow_nonneg. lia. Qed.
Lemma cutS_n c : 0<=cutS c. Proof. unfold cutS. lia. Qed.
Lemma val_n f : okf f -> 0<=val f.
Proof. intros (A & _). unfold val. apply Z.mul_nonneg_nonneg;[exact A|apply p2n]. Qed.
Lemma shift_bounds c s : 0<=c -> 0<=s -> 0<=Z.shiftr c s /\ Z.shiftr c s*2^s<=c /\ c<=(Z.shiftr c s+1)*2^s.
Proof.
 intros C S. rewrite Z.shiftr_div_pow2 by exact S.
 pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) S) as P.
 pose proof (Z.div_mod c (2^s) ltac:(lia)) as D. pose proof (Z.mod_pos_bound c (2^s) P) as M.
 pose proof (Z.div_pos c (2^s) C P) as Q.
 set (t:=2^s) in *. set (q:=c/t) in *. set (r:=c mod t) in *. clearbody t q r. nia.
Qed.
Lemma upN_ok x f : UB x f -> UB x (upN f).
Proof.
 intros ((C & A) & H). unfold upN. destruct (Z.eqb_spec (cutS (fst f)) 0) as [E|E];[repeat split;assumption|].
 pose proof (cutS_n (fst f)) as S. destruct (shift_bounds (fst f) (cutS (fst f)) C S) as (B1 & _ & B3).
 cbv zeta. split;[split;cbn [fst snd];lia|]. unfold val in *. cbn [fst snd].
 rewrite (Z.add_comm (snd f)),Z.pow_add_r,Z.mul_assoc by assumption.
 apply (Z.le_trans _ _ _ H). apply Z.mul_le_mono_nonneg_r;[apply p2n|exact B3].
Qed.
Lemma dnN_ok x f : LB x f -> LB x (dnN f).
Proof.
 intros ((C & A) & H). unfold dnN. destruct (Z.eqb_spec (cutS (fst f)) 0) as [E|E];[repeat split;assumption|].
 pose proof (cutS_n (fst f)) as S. destruct (shift_bounds (fst f) (cutS (fst f)) C S) as (B1 & B2 & _).
 cbv zeta. split;[split;cbn [fst snd];lia|]. unfold val in *. cbn [fst snd].
 rewrite (Z.add_comm (snd f)),Z.pow_add_r,Z.mul_assoc by assumption.
 refine (Z.le_trans _ _ _ _ H). apply Z.mul_le_mono_nonneg_r;[apply p2n|exact B2].
Qed.
Lemma mulF_val f g : okf f -> okf g -> okf (mulF f g) /\ val (mulF f g)=val f*val g.
Proof.
 intros (A & B) (C & D). unfold mulF,okf,val. cbn [fst snd].
 split;[split;[apply Z.mul_nonneg_nonneg;assumption|lia]|]. rewrite Z.pow_add_r by assumption. ring.
Qed.
Lemma mulU_ok x y f g : 0<=x -> 0<=y -> UB x f -> UB y g -> UB (x*y) (mulU f g).
Proof.
 intros X Y (F & A) (G & B). apply upN_ok. destruct (mulF_val f g F G) as (O & E).
 split;[exact O|]. rewrite E. apply Z.mul_le_mono_nonneg;assumption.
Qed.
Lemma mulD_ok x y f g : LB x f -> LB y g -> LB (x*y) (mulD f g).
Proof.
 intros (F & A) (G & B). apply dnN_ok. destruct (mulF_val f g F G) as (O & E).
 split;[exact O|]. rewrite E. apply Z.mul_le_mono_nonneg;[apply val_n;exact F|exact A|apply val_n;exact G|exact B].
Qed.
Lemma pow_xO x q : x^Zpos (xO q)=x^Zpos q*x^Zpos q.
Proof. rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma pow_xI x q : x^Zpos (xI q)=x*(x^Zpos q*x^Zpos q).
Proof. rewrite <-Z.pow_add_r,<-Z.pow_succ_r by lia. f_equal. lia. Qed.
Theorem powU_ok x f p : 0<=x -> UB x f -> UB (x^Zpos p) (powU f p).
Proof.
 intros X H. induction p as [q IH|q IH|].
 - rewrite pow_xI. cbn [powU]. cbv zeta. assert (N:0<=x^Zpos q) by (apply Z.pow_nonneg;exact X).
   apply mulU_ok;[exact X|apply Z.mul_nonneg_nonneg;exact N|exact H|apply mulU_ok;assumption].
 - rewrite pow_xO. cbn [powU]. cbv zeta. assert (N:0<=x^Zpos q) by (apply Z.pow_nonneg;exact X).
   apply mulU_ok;assumption.
 - rewrite Z.pow_1_r. exact H.
Qed.
Theorem powD_ok x f p : LB x f -> LB (x^Zpos p) (powD f p).
Proof.
 intro H. induction p as [q IH|q IH|].
 - rewrite pow_xI. cbn [powD]. cbv zeta. apply mulD_ok;[exact H|apply mulD_ok;exact IH].
 - rewrite pow_xO. cbn [powD]. cbv zeta. apply mulD_ok;exact IH.
 - rewrite Z.pow_1_r. exact H.
Qed.
Lemma muU_ok x f : UB x f -> UB (muL x) (muU f).
Proof. intros ((A & B) & H). unfold muU,muL,UB,okf,val in *. cbn [fst snd]. split;[split;lia|]. lia. Qed.
Lemma muD_ok x f : 1<=x -> LB x f -> LB (muL x) (muD f).
Proof.
 intros X ((A & B) & H). unfold muD,muL. destruct (Z.leb_spec 3 (4*fst f)) as [L|L].
 - unfold LB,okf,val in *. cbn [fst snd]. split;[split;lia|].
   pose proof (Z.pow_pos_nonneg 2 (snd f) ltac:(lia) B) as P. nia.
 - unfold LB,okf,val. cbn [fst snd]. split;[split;lia|]. lia.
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
Lemma UB_two a : 0<=a -> UB (2^a) (1,a).
Proof. intro A. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. lia. Qed.
Lemma LB_two a : 0<=a -> LB (2^a) (1,a).
Proof. intro A. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. lia. Qed.
Theorem lt_two x f X : UB x f -> ltT f X=true -> x<2^X.
Proof.
 intros ((A & B) & H) T. unfold ltT in T. apply andb_prop in T. destruct T as (T1 & T2).
 apply Z.leb_le in T1. apply Z.ltb_lt in T2. unfold val in H.
 replace (2^X) with (2^(X-snd f)*2^snd f) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 apply (Z.le_lt_trans _ _ _ H). apply Z.mul_lt_mono_pos_r;[apply Z.pow_pos_nonneg;lia|exact T2].
Qed.
Theorem ge_two x f X : LB x f -> geT f X=true -> 2^X<=x.
Proof.
 intros ((A & B) & H) T. unfold geT in T. apply andb_prop in T. destruct T as (T1 & T2).
 apply Z.leb_le in T1. apply Z.leb_le in T2. unfold val in H.
 replace (2^X) with (2^(X-snd f)*2^snd f) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 refine (Z.le_trans _ _ _ _ H). apply Z.mul_le_mono_nonneg_r;[apply p2n|exact T2].
Qed.
Theorem le_bounds x y f g : UB x f -> LB y g -> leF f g=true -> x<=y.
Proof.
 intros ((A & B) & H) ((C & D) & G) T. unfold leF in T. unfold val in *.
 apply (Z.le_trans _ _ _ H). refine (Z.le_trans _ _ _ _ G).
 destruct (Z.leb_spec (snd f) (snd g)) as [L|L];apply Z.leb_le in T.
 - replace (2^snd g) with (2^(snd g-snd f)*2^snd f) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
   rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply p2n|exact T].
 - replace (2^snd f) with (2^(snd f-snd g)*2^snd g) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
   rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply p2n|exact T].
Qed.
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
Lemma lamT_low i : 1<=lamT i.
Proof.
 induction i as [|i IH];[cbn [lamT];unfold lam2;lia|]. cbn [lamT]. unfold lamNext,muL. nia.
Qed.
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
Definition gainU i a b t := mulU (mulU (powU (muU (lamU i)) a) (powU (lamU i) b)) (upN (t,0)).
Definition gainD i a b t := mulD (mulD (powD (muD (lamD i)) a) (powD (lamD i) b)) (dnN (t,0)).
Theorem gainU_ok i a b t : 0<=t -> UB (muL (lamT i)^Zpos a*lamT i^Zpos b*t) (gainU i a b t).
Proof.
 intro T. pose proof (lamT_low i) as L. assert (M:0<=muL (lamT i)) by (unfold muL;lia).
 unfold gainU. apply mulU_ok.
 - apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
 - exact T.
 - apply mulU_ok;[apply Z.pow_nonneg;exact M|apply Z.pow_nonneg;lia| |].
   + apply powU_ok;[exact M|apply muU_ok;apply lamU_ok].
   + apply powU_ok;[lia|apply lamU_ok].
 - apply UB_const. exact T.
Qed.
Theorem gainD_ok i a b t : 0<=t -> LB (muL (lamT i)^Zpos a*lamT i^Zpos b*t) (gainD i a b t).
Proof.
 intro T. pose proof (lamT_low i) as L. unfold gainD. apply mulD_ok.
 - apply mulD_ok;apply powD_ok;[apply muD_ok;[exact L|apply lamD_ok]|apply lamD_ok].
 - apply LB_const. exact T.
Qed.
Theorem gain_lt i a b t X : 0<=t -> ltT (gainU i a b t) X=true -> muL (lamT i)^Zpos a*lamT i^Zpos b*t<2^X.
Proof. intros T H. exact (lt_two _ _ _ (gainU_ok i a b t T) H). Qed.
Theorem gain_ge i a b t X : 0<=t -> geT (gainD i a b t) X=true -> 2^X<=muL (lamT i)^Zpos a*lamT i^Zpos b*t.
Proof. intros T H. exact (ge_two _ _ _ (gainD_ok i a b t T) H). Qed.
