(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e131_to_f79_base d18_to_d26_hand b2_to_s3_walk e107_to_e472_return e112_to_e216_room e134_to_i06_rear e206_to_e618_low
 e210_to_e690_price e225_to_e226_exit e22_to_e57_ev e242_to_f44_endv e478_to_e478_gen e53_to_e231_rear e59_to_f07_parent e84_to_e734_frozen
 r2_to_r6_sym e111_conv_to_int e136_to_e608_balance.
From L3 Require lin3e233_train lin3e93_sweep lin3e707_cost.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h21_fail.
Import lin3d25_train lin3d28_dd lin3e93_sweep lin3b2_rle lin3e233_mark lin3e233_train lin3e626_kind lin3e247_paid lin3e93_sweep lin3e213_contact
 lin3e233_word lin3h80_wake lin3h80_last lin3e366_ends lin3e111_marg.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
(* The line's train ends in the death marker. The register behind it crosses the last suffix on blank tape. *)
Theorem line_leaf k q p I B b v R l c :
 let f:=3+z3 q p in
 scales3 q p -> 10<=v -> v+5<=f<=2*v -> (4*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 train Long (S (S p)) b (suffix k (v-1))=den R 0inf ->
 lin3e233_middle.middle q I -> (Z.of_nat B<=8*p4 q)%Z -> holding (firstOdd q I) B l (den R 0inf) c ->
 crosses (v+f) l c.
Proof.
 intros f (P & Q & Q3) V F Band Far Mid Cap Hold. pose proof (four_pos p). rewrite <-Far in Hold.
 destruct (cross_dead 5 (S p) K1 K1 p 1 q _ _ KE 0 f _ ltac:(lia) ltac:(lia) (cross_cost p q ltac:(lia) ltac:(lia)) ltac:(discriminate) (middle_margin q p I Q Mid)
  ltac:(replace f with (3+(q+S (S p))) by (unfold f,z3;lia);reflexivity)) as (len & st & Step & Good & _ & La & Len). rewrite fourS in Len.
 set (a:=paid4 (S p)) in *.
 pose proof (paid4_eq (S p)) as Pay. fold a in Pay. rewrite fourS in Pay.
 pose proof (p4plus 3 (z3 q p)) as Ef. change (3+z3 q p) with f in Ef. change (p4 3) with 64%Z in Ef.
 pose proof (lin3e216_room.compare_p4 (5+v) f ltac:(lia)) as Ev. rewrite p4plus in Ev. change (p4 5) with 1024%Z in Ev. pose proof (four_pos v).
 pose proof (lin3e216_room.compare_p4 p f ltac:(unfold f,z3;lia)). pose proof (lin3e216_room.compare_p4 q f ltac:(unfold f,z3;lia)).
 destruct (open_gap (p4 (S p)) (p4 v) KE 0 f _ _ (suffixAt K1 p) a len st B l b (suffix k (v-1)) c ltac:(rewrite fourS;lia) ltac:(discriminate)
   Good Step ltac:(lia) ltac:(lia) ltac:(unfold lin3xs6_rel.keep;cbn [isV];lia) Hold) as (Hd & V1 & d & Run & Next & M2).
 replace v with (S (v-1)) in M2 at 1 by lia.
 destruct (cross_blank 8 k (v-1) f KE 0 _ _ (B+len+(b-a)) l d ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) eq_refl (Nat.le_0_l 1) M2 ltac:(lia) Next)
  as (s & w & x & out & Fits & Paid & End & Exit).
 exists s,w,x,out. split;[lia|]. split;[replace (v+f) with (v-1+f+1) by lia;exact Paid|]. exact (conj (evstep_progress_trans _ _ _ _ Run End) Exit).
Qed.
End lin3h21_fail.

Module lin3h23_blank.
Import lin3e714_reserve lin3f07_parent lin3e136_frz lin3e626_kind.
Local Open Scope nat_scope.
Definition lineTail k v := suffix k (v-1).
Lemma finite_line k v : lin3e25_body.Fin (lineTail k v).
Proof.
 destruct (store_suffix (fun _=>True) k (v-1) I) as (R & E & _). exists R. exact E.
Qed.
(* At the first gap the extra zero of a K1 ending is already available.
   No register, residue or correction is needed on the next line. *)
Lemma short_tail r X k v a st :
 margin r X k (exitHead 0 k) (S v) a st ->
 exists d,d<=1 /\ endTail st = [S0]^^d *> lineTail k v.
Proof.
 intros [F _]. destruct st as [[[x Hd] q] Iv]. destruct F as (-> & Len & -> & _).
 exists (length Hd). split;[rewrite Len;destruct k;cbn;lia|]. unfold lineTail,suffix,suffixAt. cbn [endTail]. rewrite Len. do 2 f_equal.
Qed.
End lin3h23_blank.

Module lin3f84_kind.
Import lin3e123_tg lin3e707_cost lin3b2_rle lin3e714_reserve lin3e740_train lin3e714_train lin3e626_kind lin3e136_frz lin3e111_marg lin3h80_wake
 lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
(* cross_suffix in the sizes of a row: what it leaves fits in the size of the register. *)
Theorem far_end_d4 r P kind h q b p s R :
 (1<=r)%Z -> trainRoom P q p -> h<=1 ->
 suffix kind p=den R 0inf -> margin r (p4 P) KE h q b s ->
 exists obj len st k u b',lin3f79_base.StepOKL s obj len st /\ obj 0inf=den R 0inf /\
  margin r (p4 P) k (exitHead h k) u b' st /\ q+p+3<=u<=q+p+5 /\ (Z.of_nat len<=p4 q)%Z.
Proof.
 intros R0 (L & D & U) Hh <- M. pose proof (four_pos P) as X.
 destruct (cross_suffix r P kind p KE h q b s R0 ltac:(lia) (small_cost p (q+p+2) L ltac:(unfold limit in U;lia)) ltac:(discriminate) ltac:(discriminate) Hh M)
   as (a & len & st & k & u & b' & Step & Good & Sz & _ & Len).
 eexists _,len,st,k,u,b'. split;[exact Step|]. split;[exact (suffix_blank kind p a)|]. do 2 (split;[assumption|]).
 pose proof (lin3e216_room.compare_p4 (2+p) P ltac:(lia)) as C. rewrite p4plus in C. change (p4 2) with 16%Z in C.
 (* half the range of the value is a margin of more than the part held back *)
 destruct M as (F & m & M & B). destruct (lin3xs6_rel.zl_pos _ _ F) as (Z0 & Z1). cbn [qK] in Z0,Z1.
 pose proof (lin3xs6_rel.cut_cap r (zl s) _ R0 ltac:(lia) B) as Cap. cbn [lin3xs6_rel.keep isV] in Cap.
 destruct s as [[[j Hd] w] I]. destruct F as (_ & _ & -> & _).
 destruct Hd as [|d [|]];cbn [Mg] in M;[| |contradiction];lia.
Qed.
End lin3f84_kind.
