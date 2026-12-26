From L3 Require lin3d31_orbit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_gate lin3e258_scale lin3e259_block lin3e221_loop lin3e227_relay lin3e283_scheme lin3e283_test lin3e283_live lin3e257_measured lin3e287_test lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e38_k2 lin3e223_place lin3e313_column lin3e313_index lin3e230_enter lin3e223_eight lin3e222_child lin3e230_loop lin3e313_entry lin3e313_travel.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem relay_input n N k i t l Rt d ds row rows c :
 let ka:=level n in
 dP d=upperP ka ->
 Relay n N k i t l (denZ (upperP ka) (zoneT (d::ds) (row::rows) []) Rt) c ->
 entered d ds row rows (balanceAt ka i t) Rt c.
Proof.
 intros ka Size (_ & _ & _ & G & A & s & m & u & x & B & C & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (proj1 C) as T. rewrite upperSize in D,T.
 set (gap:=newGap ka (nextEight i) (twoExtra t) s m).
 set (R:=N.of_nat (afterChild ka gap)).
 assert (E:(Z.of_N R-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z).
 { unfold R,gap. fold ka in D. lia. }
 unfold entered. rewrite Size. exists (relayLeft ka N k i t l),u,x,R.
 refine (conj T (conj E _)).
 unfold upAt,R,ascent. rewrite Nat2N.id,upperSize,lin3d31_orbit.phiO_N. reflexivity.
Qed.
Definition oversize (x:ldat*Z*nat) ss h :=
 let '(d,r,n):=x in
 (dM d<outR d r n)%Z /\
 exists st, nth_error ss h=Some st /\ length (rsOf st)=n /\
 crossing d r st (first_bad d r n).
Lemma oversize_at x ss h :
 witnessed x ss h -> ~within x -> oversize x ss h.
Proof.
 destruct x as [[d r] n]. intros [L [st [I0 [A [F <-]]]]] N.
 apply Z.nle_gt in N. split;[exact N|]. exists st.
 exact (conj I0 (conj eq_refl (first_crossing _ _ _ L A F N))).
Qed.
Local Opaque entered first_bad oversize at_target target uniform transmit.
Theorem refused_column h (D:nat->ldat) ds e n N l Rt A z Q top c :
 let ka:=level n in let r:=currentR ka A Q in
 let tail:=row_tail (S h) D ++ ds in let rows:=D 0::tail in
 let ss:=rows_at rows z Q r top in let x:=target h D z Q r in
 (exists v, D 0=lowD ka v) -> TowD rows -> uniform (S h) D ->
 transmit h D z Q r -> ~canPay rows e z Q r top ->
 DatedInv n N l Rt rows A z Q top c ->
 oversize x ss h /\
 exists dst, trip h c dst /\ at_target x rows ss h Rt dst.
Proof.
 intros ka r tail rows ss x [v V] L G U N0 [X T].
 fold ka r ss in X,T. destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (K:fixedClass (D 0)) by (rewrite V;exact (hres2_K ka ltac:(unfold ka,level;lia))).
 assert (R:Firstd (D 0) r (rsOf st)) by (rewrite V;exact (proj2 (proj1 (proj2 T)))).
 destruct (column h D ds e st t z Q r top L K (proj1 T) R X G U) as [W B].
 split;[exact (oversize_at x _ h W (fun H=>N0 (proj2 B H)))|].
 exact (travel h D ds st t z Q r top Rt c L K (proj1 T) R X G U
   (relay_input n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt
     (D 0) tail st t c ltac:(rewrite V;reflexivity) (proj2 (proj2 T)))).
Qed.
