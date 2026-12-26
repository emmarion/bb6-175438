From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3xg8_pow lin3xg8_reg lin3w54_wfast.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3xt5_log lin3xt5_row lin3xt5_tab.
Local Open Scope Z_scope.
(* lin3xt5_base: the logarithms of the THREE FIXED NUMBERS, once for all levels, with 1000 fractional bits; and the four regular / child row functions of lin3w48_fast / lin3w54_wfast in logarithms,
   each EQUAL to the old one for all arguments: where the logarithms do not decide, the old function is evaluated.  Dates up to 870 bits (level about 430) are decided here. *)
Definition pp : Z := 1000.
Definition PN : positive := Eval vm_compute in Z.to_pos (2^pp).
Lemma PN_ok : 2^pp=Z.pos PN*1. Proof. vm_compute. reflexivity. Qed.
Lemma pp_low : 140<=pp. Proof. vm_compute. discriminate. Qed.
Lemma pp_high : pp<=1022. Proof. vm_compute. discriminate. Qed.
Definition a1v : Z := Eval vm_compute in bU PN (lxU 1).
Definition m1v : Z := Eval vm_compute in bU PN (mxU (lxU 1)).
Definition b1v : Z := Eval vm_compute in bD PN (lamD 1).
Definition n1v : Z := Eval vm_compute in bD PN (lin3w08_pow.muD (lamD 1)).
Definition m2v : Z := Eval vm_compute in bU PN (mxU (lxU 2)).
Definition n2v : Z := Eval vm_compute in bD PN (lin3w08_pow.muD (lamD 2)).
Lemma top_v f v : posb f=true -> v=bU PN f*1 -> up pp f v.
Proof. intros H ->. exact (up_scale pp PN 1 f PN_ok ltac:(discriminate) (posb_ok f H)). Qed.
Lemma bot_v f v : posb f=true -> v=bD PN f*1 -> dn pp f v.
Proof. intros H ->. exact (dn_scale pp PN 1 f PN_ok ltac:(discriminate) (posb_ok f H)). Qed.
Lemma A1 : up pp (lxU 1) a1v. Proof. apply top_v;[vm_compute;reflexivity|vm_cast_no_check (eq_refl a1v)]. Qed.
Lemma M1 : up pp (mxU (lxU 1)) m1v. Proof. apply top_v;[vm_compute;reflexivity|vm_cast_no_check (eq_refl m1v)]. Qed.
Lemma B1 : dn pp (lamD 1) b1v. Proof. apply bot_v;[vm_compute;reflexivity|vm_cast_no_check (eq_refl b1v)]. Qed.
Lemma N1 : dn pp (muD (lamD 1)) n1v. Proof. apply bot_v;[vm_compute;reflexivity|vm_cast_no_check (eq_refl n1v)]. Qed.
Lemma M2 : up pp (mxU (lxU 2)) m2v. Proof. apply top_v;[vm_compute;reflexivity|vm_cast_no_check (eq_refl m2v)]. Qed.
Lemma N2 : dn pp (muD (lamD 2)) n2v. Proof. apply bot_v;[vm_compute;reflexivity|vm_cast_no_check (eq_refl n2v)]. Qed.
Lemma S1 : atleast 147 (lamD 1). Proof. unfold atleast. vm_compute. discriminate. Qed.
Lemma S2 : atleast 594 (lamD 2). Proof. unfold atleast. vm_compute. discriminate. Qed.
Lemma S3 : atleast 1023 (lamD 3). Proof. unfold atleast. vm_compute. discriminate. Qed.
Lemma keep (a b:bool) : (a=true -> b=true) -> (if a then true else b)=b.
Proof. destruct a;intro H;[symmetry;exact (H eq_refl)|reflexivity]. Qed.
Definition levelN (k z:nat) (X F U2 U3 U4:Z) (us:list Z) : bool := if levelL pp a1v m1v b1v n1v m2v n2v k z X F U2 U3 U4 us then true else lin3xg8_reg.q_w48_fast_levelF k z X F U2 U3 U4 us.
Theorem levelN_ok k z X F U2 U3 U4 us : levelN k z X F U2 U3 U4 us=lin3w48_fast.levelF k z X F U2 U3 U4 us.
Proof. unfold levelN. rewrite lin3xg8_reg.q_w48_fast_levelF_ok. apply keep. exact (level_l pp pp_low pp_high _ _ _ _ _ _ A1 M1 B1 N1 M2 N2 S1 S2 S3 k z X F U2 U3 U4 us). Qed.
Definition restN (k z:nat) (X U2 U3 U4:Z) (us:list Z) : bool := if restL pp a1v m1v b1v n1v m2v n2v k z X U2 U3 U4 us then true else lin3xg8_reg.q_w48_fast_restF k z X U2 U3 U4 us.
Theorem restN_ok k z X U2 U3 U4 us : restN k z X U2 U3 U4 us=lin3w48_fast.restF k z X U2 U3 U4 us.
Proof. unfold restN. rewrite lin3xg8_reg.q_w48_fast_restF_ok. apply keep. exact (rest_l pp pp_low pp_high _ _ _ _ _ _ A1 M1 B1 N1 M2 N2 S1 S2 S3 k z X U2 U3 U4 us). Qed.
Definition restUN (k z:nat) (X U2 U3 U4:Z) (us:list Z) : bool := if restUL pp a1v m1v b1v n1v m2v n2v k z X U2 U3 U4 us then true else lin3xg8_reg.q_w48_fast_restUF k z X U2 U3 U4 us.
Theorem restUN_ok k z X U2 U3 U4 us : restUN k z X U2 U3 U4 us=lin3w48_fast.restUF k z X U2 U3 U4 us.
Proof. unfold restUN. rewrite lin3xg8_reg.q_w48_fast_restUF_ok. apply keep. exact (restU_l pp pp_low pp_high _ _ _ _ _ _ A1 M1 B1 N1 M2 N2 S1 S2 S3 k z X U2 U3 U4 us). Qed.
Definition levelEN (k z:nat) (X F U2 U3 U4:Z) (us:list Z) : bool := if levelEL pp a1v m1v b1v n1v m2v n2v k z X F U2 U3 U4 us then true else lin3xg8_reg.q_w54_wfast_levelEF k z X F U2 U3 U4 us.
Theorem levelEN_ok k z X F U2 U3 U4 us : levelEN k z X F U2 U3 U4 us=lin3w54_wfast.levelEF k z X F U2 U3 U4 us.
Proof. unfold levelEN. rewrite lin3xg8_reg.q_w54_wfast_levelEF_ok. apply keep. exact (levelE_l pp pp_low pp_high _ _ _ _ _ _ A1 M1 B1 N1 M2 N2 S1 S2 S3 k z X F U2 U3 U4 us). Qed.
