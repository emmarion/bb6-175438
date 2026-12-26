From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e13_turn lin3e20_zone lin3e213_train lin3e221_loop lin3e223_place lin3e306_contact lin3e306_descend lin3e306_gap lin3e371_end lin3e51_wakef lin3e521_scale lin3e525_bridge lin3e525_relay lin3e52_even lin3e539_limit lin3e539_unwind lin3e53_q3 lin3e540_touch lin3e59_chain lin3e610_shift lin3e611_train lin3e615_edit lin3e628_space lin3e633_edit lin3e691_drive lin3e691_law lin3e692_band lin3e692_train lin3e693_space lin3e694_tail lin3e779_drive lin3e93_sweep lin3r_round lin3r_rules.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e306_contact lin3e306_descend lin3e306_gap lin3e371_end lin3e521_scale lin3e525_relay lin3e539_limit lin3e539_unwind lin3e540_touch lin3e525_bridge lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e203_ret.power p4 reward.
From L3 Require Import lin3e213_train lin3e691_drive lin3e691_law lin3e692_band lin3e692_train lin3e628_space lin3e610_shift lin3e59_chain lin3e51_wakef lin3e13_turn lin3e693_space lin3e694_tail lin3e611_train lin3e53_q3 lin3e52_even lin3e371_end lin3e779_drive lin3e633_edit lin3e615_edit lin3e93_sweep.
Local Open Scope nat_scope.
Definition receipt n Q p e (t:bool) u f w y R :=
 exists ds ss Bs C x v,
 let h:=lin3e306_descend.left_gap C v in
 let J:=(endValue (PEof C) p (lin3e306_gap.deficit C x h)-Z.of_nat f)%Z in
 let M:=contact_mass C x h+trainMass p+(10+f) in
 w=refill ds ss (atDate (level n) Q) (Z.to_nat (reward C p x v)) /\
 keep n Q ds ss Bs /\ spacing C p /\ dbHeight C p=e /\ contact_info C x v /\
 driveBand e J /\ bres J=f mod 4 /\
 if t then onePaid e (u-1) J M y /\
     lin3e52_even.fzV (endSize (S e) (u-1)) 0inf=den R 0inf
 else (Z.of_nat y=trainPayment e u J M /\ p4 (S (u+e))<=Z.of_nat y)%Z /\
     fzB (S (u+e)) 0inf=den R 0inf.
Theorem keep_marker n Fb Q p e u f w c :
 roomAt n Q -> wide_scales4 e u -> (Z.of_nat f<=p4 (e-1))%Z ->
 exactDrive n Fb Q p e false u f w c ->
 exists dst y R,c -[tm]->+ dst /\ receipt n Q p e false u f w y R /\
 freeAt n Fb R (S Q) (paidRows y w) dst.
Proof.
 intros Room Scale G (ds & ss & Bs & C & x & v & W & Sp & E & D & K & H & Stop).
 subst e. set (h:=lin3e306_descend.left_gap C v) in *.
 pose proof Sp as (P & U).
 pose proof (drive_band (PEof C) p (lin3e306_gap.deficit C x h) f P U
    (proj1 (proj1 D)) (proj1 H) G) as B.
 destruct (marker_finish _ _ _ _ _ _ Scale B Stop) as (y & Run & Price).
 pose proof K as (s & m & Data & Ge & Gap).
 destruct (lin3e59_chain.Fin_fzB (S (u+dbHeight C p)) 0inf (ex_intro _ (@nil run) eq_refl)) as (R & F).
 specialize (Gap (y+2) R (upperP (level n))). rewrite <-F in Gap.
 replace (y+2-2) with y in Gap by lia. rewrite <- (lin3e13_turn.rs_tl0_rep y _) in Gap.
 destruct (shift_room_word n Fb Q s m Bs (repeat Tp (S y)) (fzB (S (u+dbHeight C p)) 0inf) R _
    Room Data Ge eq_refl Gap) as (dst & Step & End).
 exists dst,y,R. split;[exact (progress_trans _ _ _ _ Run Step)|].
 split;[|rewrite W,pay_refill;exact End].
 exists ds,ss,Bs,C,x,v. split;[exact W|]. split;[exact K|].
 split;[exact Sp|]. split;[reflexivity|]. split;[exact D|].
 split;[exact B|]. split;[exact (drive_digit C x v p f)|].
 exact (conj Price F).
Qed.
Theorem keep_one n Fb Q p e a f w c :
 roomAt n Q -> frozenScale e a -> (Z.of_nat f<=p4 (e-1))%Z ->
 exactDrive n Fb Q p e true (S a) f w c ->
 exists dst y R,c -[tm]->+ dst /\ receipt n Q p e true (S a) f w y R /\
 freeAt n Fb R (S Q) (paidRows y w) dst.
Proof.
 intros Room Scale G (ds & ss & Bs & C & x & v & W & Sp & E & D & K & H & Stop).
 subst e. set (h:=lin3e306_descend.left_gap C v) in *.
 pose proof Sp as (P & U).
 pose proof (drive_band (PEof C) p (lin3e306_gap.deficit C x h) f P U
    (proj1 (proj1 D)) (proj1 H) G) as B.
 destruct (finish_one _ _ _ _ _ _ Scale B Stop) as (y & Run & Price).
 pose proof K as (s & m & Data & Ge & Gap).
 destruct (lin3e53_q3.Fin_fzV (endSize (S (dbHeight C p)) a)) as (R & F).
 specialize (Gap (y+2) R (upperP (level n))). rewrite <-F in Gap.
 replace (y+2-2) with y in Gap by lia. rewrite <- (lin3e13_turn.rs_tl0_rep y _) in Gap.
 destruct (shift_room_word n Fb Q s m Bs (repeat Tp (S y)) (lin3e52_even.fzV (endSize (S (dbHeight C p)) a) 0inf) R _
    Room Data Ge eq_refl Gap) as (dst & Step & End).
 exists dst,y,R. split;[exact (progress_trans _ _ _ _ Run Step)|].
 split;[|rewrite W,pay_refill;exact End].
 exists ds,ss,Bs,C,x,v. split;[exact W|]. split;[exact K|].
 split;[exact Sp|]. split;[reflexivity|]. split;[exact D|].
 split;[exact B|]. split;[exact (drive_digit C x v p f)|].
 replace (S a-1) with a by lia. exact (conj Price F).
Qed.
