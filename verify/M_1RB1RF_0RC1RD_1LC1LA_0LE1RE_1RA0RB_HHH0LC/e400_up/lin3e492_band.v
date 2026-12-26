From L3 Require lin3e134_tok.
From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_hcr lin3e92_inv lin3e115_entry lin3e222_guard lin3e37_lean lin3e492_prices lin3e26_step lin3e94_reg.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cycle_bounds ka i j w :
 (6<=ka)%nat -> (2<=j)%nat -> expOK i j -> (i+6<=12*ka)%nat ->
 Z.of_nat w=cycleGap ka i j ->
 let y:=childTest ka (i+6) (S (S j)) w in 0<=y /\ 2*y<=m5K ka.
Proof.
 intros K0 J E I W.
 assert (K:(3<=ka)%nat) by lia.
 pose proof (proj1 (linear_price ka i j K0 J ltac:(lia) E)) as C.
 pose proof (proj2 (linear_price ka (i+6) (S (S j)) K0 ltac:(lia) I
    ltac:(unfold lin3e134_tok.expZ;unfold expOK in E;lia))) as H.
 unfold cycleGap in W.
 destruct (remT_range ka K i j J E C) as (U & _).
 set (x:=remT ka i j) in *.
 assert (T:0<=x) by lia.
 set (cr:=crK ka).
 assert (A:remT ka (i+2) (S j)=reOf cr x) by (symmetry;apply (remT_re ka K i j J E)).
 assert (B:remT ka (i+4) (S j)=reOf cr (256*x+cr)).
 { replace (i+4)%nat with (i+2+2)%nat by lia. unfold cr,x.
   rewrite (remT_f ka K i j J E). symmetry. apply (remT_re ka K);[exact J|unfold expOK in *;lia]. }
 assert (L:remT ka (i+6) (S (S j))=reOf cr (remT ka (i+4) (S j))).
 { replace (i+6)%nat with (i+4+2)%nat by lia.
   symmetry. apply (remT_re ka K);[lia|unfold expOK in *;lia]. }
 assert (Y:childTest ka (i+6) (S (S j)) w=YzFK ka x).
 { unfold childTest. rewrite W,L,B,A. reflexivity. }
 unfold bandR in H. apply Z.leb_le in H. rewrite L,B in H.
 cbv zeta. rewrite Y. split.
 - exact (Yz0_K ka K x T).
 - exact (Yz5_K ka K x T H).
Qed.
