From L3 Require lin3ex7_c_w11_tests lin3ex7_c_w12_level lin3ex7_c_w17_rest lin3ex7_c_w17_two lin3ex7_c_w18_two lin3ex7_c_w24_two lin3ex7_c_w36_test lin3ex7_c_z01_tie lin3ex7_pow lin3w48_fast.
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require Import lin3ex7_pow lin3ex7_c_w11_tests.
Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).
Notation ent := lin3w48_fast.ent.
Notation Build_ent := lin3w48_fast.Build_ent.
Notation eMU := lin3w48_fast.eMU.
Notation eLU := lin3w48_fast.eLU.
Notation eMD := lin3w48_fast.eMD.
Notation eLD := lin3w48_fast.eLD.
Notation eKU := lin3w48_fast.eKU.
Notation eKL := lin3w48_fast.eKL.
Notation eTD := lin3w48_fast.eTD.
Notation eTU := lin3w48_fast.eTU.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Open Scope Z_scope.
Lemma lz (a b:bool) : (a &&& b)=(a && b)%bool. Proof. destruct a;reflexivity. Qed.
Definition leZ (f g:fl) : bool :=
 if snd f<=?snd g then fst f<=?fst g*2^(lin3ex7_pow.capS (snd g-snd f)) else if lin3ex7_pow.capB (snd f-snd g) then fst f*2^(snd f-snd g)<=?fst g else false.
Lemma leZ_eq f g : leZ f g=leS f g.
Proof. unfold leZ,leS. destruct (snd f<=?snd g);[reflexivity|]. destruct (lin3ex7_pow.capB (snd f-snd g));reflexivity. Qed.
Definition entOf (j:nat) (X:Z) (lu ld ku kl:fl) : ent :=
 {| eMU:=mxU lu; eLU:=lu; eMD:=muD ld; eLD:=ld; eKU:=ku; eKL:=kl;
    eTD:=mulD (mulD (decD ld) (1,36+16*Z.of_nat j)) (1,X); eTU:=mulU (mulU lu (1,36+16*Z.of_nat j)) (1,X) |}.
Definition direct (k:nat) (X:Z) (j:nat) : ent := entOf j X (lxU (S j)) (lamD (S j)) (kU k j) (kL k j).
Definition stepU (f:fl) : fl := let h:=mulU f (mxU f) in mulU h h.
Fixpoint tabs (X:Z) (n j:nat) (lu ld ku kl:fl) : list ent :=
 match n with O=>nil | S n'=>entOf j X lu ld ku kl::
  (let lu':=stepU lu in let ld':=nextD ld in tabs X n' (S j) lu' ld' (mulU (mulU (1,34) (powU lu 15)) ku) (mulD (mulD (1022,24) (powD ld 15)) kl)) end.
Definition table (k:nat) (X:Z) (n:nat) : list ent := tabs X n 0 (lxU 1) (lamD 1) (kU k 0) (kL k 0).
Definition getE (k:nat) (X:Z) (tb:list ent) (j:nat) : ent := match nth_error tb j with Some e=>e | None=>direct k X j end.
Lemma lx_next j : lxU (S j)=stepU (lxU j). Proof. reflexivity. Qed.
Lemma ld_next j : lamD (S j)=nextD (lamD j). Proof. reflexivity. Qed.
Lemma ku_next k j : kU k (S j)=mulU (mulU (1,34) (powU (lxU (S j)) 15)) (kU k j). Proof. reflexivity. Qed.
Lemma kl_next k j : kL k (S j)=mulD (mulD (1022,24) (powD (lamD (S j)) 15)) (kL k j). Proof. reflexivity. Qed.
Lemma tabs_next X n j lu ld ku kl : tabs X (S n) j lu ld ku kl=
 entOf j X lu ld ku kl::tabs X n (S j) (stepU lu) (nextD ld) (mulU (mulU (1,34) (powU lu 15)) ku) (mulD (mulD (1022,24) (powD ld 15)) kl).
Proof. reflexivity. Qed.
Lemma nth_next {A} (a:A) l i : nth_error (a::l) (S i)=nth_error l i. Proof. reflexivity. Qed.
Lemma tabs_at k X n : forall j i,(i<n)%nat -> nth_error (tabs X n j (lxU (S j)) (lamD (S j)) (kU k j) (kL k j)) i=Some (direct k X (j+i)).
Proof.
 induction n as [|n IH];intros j i H;[exfalso;clear -H;lia|]. destruct i as [|i].
 - rewrite Nat.add_0_r. reflexivity.
 - rewrite Nat.add_succ_r,tabs_next,nth_next,<-lx_next,<-ld_next,<-ku_next,<-kl_next. apply (IH (S j) i). clear -H. lia.
Qed.
Lemma tabs_len X n : forall j a b c d,length (tabs X n j a b c d)=n.
Proof. induction n as [|n IH];intros j a b c d;[reflexivity|]. cbn [tabs length]. f_equal. apply IH. Qed.
Local Opaque mulU mulD powU powD lxU lamD kU kL mxU lin3w08_pow.muD decD leS zpU zpD.
Theorem get_eq k X n j : getE k X (table k X n) j=direct k X j.
Proof.
 unfold getE,table. destruct (Nat.lt_ge_cases j n) as [L|L].
 - pose proof (tabs_at k X n 0 j L) as E. rewrite E. reflexivity.
 - rewrite (proj2 (nth_error_None _ _)) by (rewrite tabs_len;exact L). reflexivity.
Qed.
Definition gUe (e:ent) (U I:Z) : fl := mulU (zpU (eMU e) I) (zpU (eLU e) (U-I)).
Definition gDe (e:ent) (U I:Z) : fl := mulD (zpD (eMD e) I) (zpD (eLD e) (U-I)).
Definition safeE (e:ent) (H X:Z) : bool := (0<=?X) &&& leZ (mulU (4097,0) (mulU (gUe e H (H/2)) (eKU e))) (mulD (1,10) (eTD e)).
Definition zeroE (e:ent) (U X:Z) : bool := (0<=?X) &&& leZ (mulU (1,12) (mulU (zpU (eLU e) U) (eKU e))) (mulD (4095,3) (eTD e)).
Definition highE (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (1,4) (eTU e)) (mulD (gDe e U I) (eKL e)).
Definition overE (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (2,0) (eTU e)) (mulD (gDe e U I) (eKL e)).
Definition underE (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (61440,0) (mulU (gUe e U I) (eKU e))) (mulD (360360,0) (eTD e)).
Definition over3E (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (5,0) (eTU e)) (mulD (16,0) (mulD (gDe e U I) (eKL e))).
Definition tollE (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (32771,0) (eTU e)) (mulD (3072,0) (mulD (gDe e U I) (eKL e))).
Local Tactic Notation "entry" reference(E) reference(T) := unfold E,gUe,gDe,direct,entOf;cbn [eMU eLU eMD eLD eKU eKL eTD eTU];rewrite lz,leZ_eq;unfold T,topD,topU,gU,gD;reflexivity.
Section Tests.
Variables (k j:nat) (U I X:Z).
Lemma safe_e : safeE (direct k X j) U X=safeT k j U X. Proof. entry safeE safeT. Qed.
Lemma zero_e : zeroE (direct k X j) U X=zeroT k j U X. Proof. entry zeroE zeroT. Qed.
Lemma high_e : highE (direct k X j) U I X=highT k j U I X. Proof. entry highE highT. Qed.
Lemma over_e : overE (direct k X j) U I X=lin3ex7_c_w17_two.overT k j U I X. Proof. entry overE lin3ex7_c_w17_two.overT. Qed.
Lemma under_e : underE (direct k X j) U I X=lin3ex7_c_w17_two.underT k j U I X. Proof. entry underE lin3ex7_c_w17_two.underT. Qed.
Lemma over3_e : over3E (direct k X j) U I X=lin3ex7_c_w18_two.over3T k j U I X. Proof. entry over3E lin3ex7_c_w18_two.over3T. Qed.
Lemma toll_e : tollE (direct k X j) U I X=lin3ex7_c_w24_two.tollT k j U I X. Proof. entry tollE lin3ex7_c_w24_two.tollT. Qed.
End Tests.
From L3 Require Import lin3ex7_c_w12_level.
Definition cutE (e:ent) (U M X:Z) : bool :=
 (9<=?U) &&& (U<?M) &&& safeE e (U-1) X &&& highE e U (U/2) X &&& highE e U (U/2-2) X &&& zeroE e (M-1) X.
Lemma cut_e k j U M X : cutE (direct k X j) U M X=cutT k j U M X.
Proof.
 unfold cutE,cutT. rewrite !lz,safe_e,!high_e,zero_e.
 destruct (9<=?U),(U<?M),(safeT k j (U-1) X),(highT k j U (U/2) X),(highT k j U (U/2-2) X),(zeroT k j (M-1) X);reflexivity.
Qed.
Definition aboveE k X tb (U4:Z) us (i:nat) : bool :=
 let U:=List.nth i us 0 in let M:=markZ U4 us i in let e:=getE k X tb (S (S (S i))) in
 (9<=?U) &&& (if U<?M then bigT k U &&& cutE e U M X else (U=?M) &&& safeE e (U-1) X).
Lemma above_e k X n U4 us i : aboveE k X (table k X n) U4 us i=aboveT k X U4 us i.
Proof.
 unfold aboveE,aboveT. cbv zeta. rewrite get_eq,!lz,cut_e,safe_e. f_equal.
 destruct (nth i us 0<?markZ U4 us i);[apply andb_comm|reflexivity].
Qed.
Fixpoint allE (f:nat -> bool) (l:list nat) : bool := match l with nil=>true | i::t=>f i &&& allE f t end.
Lemma all_e f g l : (forall i,f i=g i) -> allE f l=forallb g l.
Proof. intro H. induction l as [|i l IH];[reflexivity|]. cbn [allE forallb]. rewrite lz,IH,H. reflexivity. Qed.
Definition upF k X tb z U4 us : bool := (Z.of_nat k<=?lin3ex7_pow.wS) &&& allE (aboveE k X tb U4 us) (List.seq 0 z).
Lemma up_e k X n z U4 us : upF k X (table k X n) z U4 us=(List.forallb (aboveT k X U4 us) (List.seq 0 z) && (Z.of_nat k<=?lin3ex7_pow.wS))%bool.
Proof. unfold upF. rewrite lz,(all_e _ (aboveT k X U4 us) _ (above_e k X n U4 us)). apply andb_comm. Qed.
Definition levelF k z (X F U2 U3 U4:Z) us : bool :=
 let tb:=table k X (3+z) in
 bigT k U2 &&& cutE (getE k X tb 0) U2 (F+1) X &&& bigT k U3 &&& cutE (getE k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& cutE (getE k X tb 2) U4 ((U3-9)/4) X
  &&& upF k X tb z U4 us.
Theorem level_eq k z X F U2 U3 U4 us : levelF k z X F U2 U3 U4 us=levelT k z X F U2 U3 U4 us.
Proof.
 unfold levelF,levelT. cbv zeta. rewrite !get_eq,up_e,!lz,!cut_e.
 generalize (cutT k 0 U2 (F+1) X) (bigT k U2) (cutT k 1 U3 ((U2-9)/4) X) (bigT k U3) (cutT k 2 U4 ((U3-9)/4) X) (bigT k U4).
 intros a b c d e f. destruct a,b,c,d,e,f;reflexivity.
Qed.
Definition restF k z (X U2 U3 U4:Z) us : bool :=
 let tb:=table k X (3+z) in
 (9<=?U2) &&& bigT k U3 &&& cutE (getE k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& cutE (getE k X tb 2) U4 ((U3-9)/4) X &&& upF k X tb z U4 us.
Theorem rest_eq k z X U2 U3 U4 us : restF k z X U2 U3 U4 us=lin3ex7_c_w17_rest.restT k z X U2 U3 U4 us.
Proof.
 unfold restF,lin3ex7_c_w17_rest.restT. cbv zeta. rewrite !get_eq,up_e,!lz,!cut_e.
 generalize (9<=?U2) (cutT k 1 U3 ((U2-9)/4) X) (bigT k U3) (cutT k 2 U4 ((U3-9)/4) X) (bigT k U4).
 intros a b c d e. destruct a,b,c,d,e;reflexivity.
Qed.
Definition oddRowE k (e:ent) (U M X:Z) : bool :=
 (U mod 2=?1) &&& (U+2<=?M) &&& (2*(16*Z.of_nat k+80)<=?U) &&& safeE e (U-1) X &&& over3E e U (U/2) X &&& underE e U (U/2) X
  &&& highE e (U+1) ((U+1)/2) X &&& highE e (U+1) ((U+1)/2-2) X &&& zeroE e (M-1) X.
Lemma oddRow_e k j U M X : oddRowE k (direct k X j) U M X=lin3ex7_c_w36_test.oddRowT k j U M X.
Proof.
 unfold oddRowE,lin3ex7_c_w36_test.oddRowT. rewrite !lz,safe_e,over3_e,under_e,!high_e,zero_e.
 generalize (U mod 2=?1) (U+2<=?M) (2*(16*Z.of_nat k+80)<=?U) (safeT k j (U-1) X) (lin3ex7_c_w18_two.over3T k j U (U/2) X) (lin3ex7_c_w17_two.underT k j U (U/2) X)
  (highT k j (U+1) ((U+1)/2) X) (highT k j (U+1) ((U+1)/2-2) X) (zeroT k j (M-1) X).
 intros a b c d e f g h i. destruct a,b,c,d,e,f,g,h,i;reflexivity.
Qed.
Definition restUF k z (X U2 U3 U4:Z) us : bool :=
 let tb:=table k X (3+z) in
 (9<=?U2) &&& oddRowE k (getE k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& cutE (getE k X tb 2) U4 ((U3-9)/4) X &&& upF k X tb z U4 us.
Theorem restU_eq k z X U2 U3 U4 us : restUF k z X U2 U3 U4 us=lin3ex7_c_w36_test.restU k z X U2 U3 U4 us.
Proof.
 unfold restUF,lin3ex7_c_w36_test.restU. cbv zeta. rewrite !get_eq,up_e,!lz,cut_e,oddRow_e.
 generalize (9<=?U2) (lin3ex7_c_w36_test.oddRowT k 1 U3 ((U2-9)/4) X) (cutT k 2 U4 ((U3-9)/4) X) (bigT k U4).
 intros a b c d. destruct a,b,c,d;reflexivity.
Qed.
Definition tieF k z (X F U2 U3 U4:Z) us : bool :=
 let tb:=table k X (3+z) in
 bigT k U2 &&& cutE (getE k X tb 0) U2 (F+1) X &&& bigT k U3 &&& cutE (getE k X tb 1) U3 ((U2-9)/4) X &&& (9<=?U4) &&& (U4=?(U3-9)/4) &&& safeE (getE k X tb 2) (U4-1) X
  &&& upF k X tb z U4 us.
Theorem tie_eq k z X F U2 U3 U4 us : tieF k z X F U2 U3 U4 us=lin3ex7_c_z01_tie.tieT k z X F U2 U3 U4 us.
Proof.
 unfold tieF,lin3ex7_c_z01_tie.tieT. cbv zeta. rewrite !get_eq,up_e,!lz,!cut_e,safe_e.
 generalize (cutT k 0 U2 (F+1) X) (bigT k U2) (cutT k 1 U3 ((U2-9)/4) X) (bigT k U3) (9<=?U4) (U4=?(U3-9)/4) (safeT k 2 (U4-1) X).
 intros a b c d e f g. destruct a,b,c,d,e,f,g;reflexivity.
Qed.
End WidthS.
